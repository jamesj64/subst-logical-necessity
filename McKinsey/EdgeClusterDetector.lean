module

public import McKinsey.EdgeClusterFrame
public import McKinsey.Encoding

/-! Detection of a minimal guarded coordinate, and the formulas describing
vertices and represented edges. The exact endpoint-color test distinguishes
target edges, so all edges can share one guard letter and one copy letter. -/

@[expose] public section
namespace McKinsey.EdgeCluster
open Formula
open ClusterSize (ord_conj ord_dia ord_all)
noncomputable section
open Classical

/-- No strictly later coordinate carries a guarded world, and both values
of q occur on guarded copies of the current coordinate. -/
structure GuardedCluster {α : Type*} [Preorder α] (V : ℕ → α → Prop)
    (G q : Formula) (x : α) : Prop where
  minimal : ∀ t, x ≤ t → orderSat V t G → t ≤ x
  both : ∀ b : Bool, ∃ t, x ≤ t ∧ t ≤ x ∧ orderSat V t G ∧ (orderSat V t q ↔ b = true)

/-- On any finite cone, a possible guarded cycle is exactly a reachable
minimal guarded cluster with both labels. -/
theorem possible_cycle_iff {α : Type*} [Preorder α] (V : ℕ → α → Prop)
    (z : α) (G q : Formula) (finite : (Set.Ici z).Finite) :
    orderSat V z (cycleTest G q).dia ↔ ∃ x, z ≤ x ∧ GuardedCluster V G q x := by
  rw [ord_dia]
  constructor
  · rintro ⟨w, hzw, hw⟩
    obtain ⟨hg, next⟩ := (ord_conj ..).mp hw
    let S : Set α := {t | w ≤ t ∧ orderSat V t G}
    have fin : S.Finite := finite.subset fun _ ht => hzw.trans ht.1
    obtain ⟨x, hx⟩ := fin.exists_maximal (show S.Nonempty from ⟨w, le_rfl, hg⟩)
    obtain ⟨hwx, hG⟩ := hx.1
    have ret (t) (hxt : x ≤ t) (ht : orderSat V t G) : t ≤ x :=
      hx.2 (show t ∈ S from ⟨hwx.trans hxt, ht⟩) hxt
    obtain ⟨pos, neg⟩ := (ord_conj ..).mp (next x hwx hG)
    refine ⟨x, hzw.trans hwx, ret, ?_⟩
    intro b
    cases b with
    | false =>
      obtain ⟨t, ht, h⟩ := (ord_dia ..).mp neg
      obtain ⟨hGt, hq⟩ := (ord_conj ..).mp h
      exact ⟨t, ht, ret t ht hGt, hGt, by simpa using (show ¬orderSat V t q from hq)⟩
    | true =>
      obtain ⟨t, ht, h⟩ := (ord_dia ..).mp pos
      obtain ⟨hGt, hq⟩ := (ord_conj ..).mp h
      exact ⟨t, ht, ret t ht hGt, hGt, by simpa using hq⟩
  · rintro ⟨x, hzx, hm⟩
    obtain ⟨p, hxp, hpx, hp, hq⟩ := hm.both true
    obtain ⟨n, hxn, _, hn, hnq⟩ := hm.both false
    refine ⟨p, hzx.trans hxp, (ord_conj ..).mpr ⟨hp, ?_⟩⟩
    intro t hpt ht
    have htx := hm.minimal t (hxp.trans hpt) ht
    exact (ord_conj ..).mpr ⟨(ord_dia ..).mpr ⟨p, htx.trans hxp, (ord_conj ..).mpr ⟨hp, hq.mpr rfl⟩⟩,
      (ord_dia ..).mpr ⟨n, htx.trans hxn, (ord_conj ..).mpr ⟨hn, fun h => Bool.noConfusion (hnq.mp h)⟩⟩⟩

theorem guarded_dup {V : Model} {G q : Formula} {x : World} (hm : GuardedCluster V G q x) :
    x.H = {x.Y} := by
  by_contra hd
  have rigid (t : World) (hxt : x ≤ t) (htx : t ≤ x) : t = x := by
    obtain ⟨ey, eh⟩ := coords_of_mutual htx hxt
    have ht : t.bit = false := Bool.eq_false_iff.mpr fun hb => hd (ey ▸ eh ▸ t.bit_ok hb)
    exact world_ext ey eh (ht.trans (Bool.eq_false_iff.mpr (fun hb => hd (x.bit_ok hb))).symm)
  obtain ⟨p, hp, hp', _, hq⟩ := hm.both true
  obtain ⟨n, hn, hn', _, hnq⟩ := hm.both false
  rw [rigid p hp hp'] at hq
  rw [rigid n hn hn'] at hnq
  exact Bool.noConfusion (hnq.mp (hq.mpr rfl))

/-- The finite conjunction describing exactly which tests hold in a domain. -/
def profile {α : Type*} (domain chosen : Finset α) (test : α → Formula) : Formula :=
  allOf domain fun i => signed (i ∈ chosen) (test i)

theorem eval_profile {α : Type*} (domain chosen : Finset α) (test : α → Formula)
    (Γ : Logic) (a : Assignment) : eval Γ a (profile domain chosen test) ↔
    ∀ i ∈ domain, i ∈ chosen ↔ eval Γ a (test i) := by
  rw [profile, eval_allOf]
  apply forall₂_congr
  intro i _
  by_cases hi : i ∈ chosen <;> simp [signed, hi]

private theorem profile_eq {α : Type*} {domain chosen actual : Finset α}
    (hc : chosen ⊆ domain) (ha : actual ⊆ domain) :
    (∀ i ∈ domain, i ∈ chosen ↔ i ∈ actual) ↔ actual = chosen := by
  constructor
  · intro h
    exact Finset.Subset.antisymm (fun i hi => (h i (ha hi)).mpr hi)
      (fun i hi => (h i (hc hi)).mp hi)
  · rintro rfl
    simp

theorem sat_profile {α : Type*} {domain chosen actual : Finset α} (test : α → Formula)
    (V : Model) (z : World) (hc : chosen ⊆ domain) (ha : actual ⊆ domain)
    (tests : ∀ i ∈ domain, orderSat V z (test i) ↔ i ∈ actual) :
    orderSat V z (profile domain chosen test) ↔ actual = chosen := by
  rw [profile, ord_all, ← profile_eq hc ha]
  apply forall₂_congr
  intro i hi
  by_cases h : i ∈ chosen
  · simp [signed, h, tests i hi]
  · simp only [signed, h, ↓reduceIte, false_iff]
    exact (tests i hi).not

def color (r : World) (V : Model) (u : ℕ) : ℕ :=
  chooseColor r.Y r.nonempty.choose (fun p => V p (endpoint u))

theorem color_mem (r : World) (V : Model) (u : ℕ) : color r V u ∈ r.Y :=
  chooseColor_mem r.nonempty.choose_spec _

def vertexTest (r : World) (i : ℕ) : Formula := (colorCell r.Y r.nonempty.choose i).box.dia

theorem sat_vertexTest (r : World) (V : Model) (z : World) (i : ℕ) :
    orderSat V z (vertexTest r i) ↔ i ∈ z.Y.image (color r V) := by
  have cell (u : ℕ) : orderSat V (endpoint u) (colorCell r.Y r.nonempty.choose i) ↔
      color r V u = i := by
    let v := orderSat V (endpoint u)
    have hv : IsClassical v := ⟨id, fun _ _ => Iff.rfl⟩
    exact (congrFun (classical_determined hv) _).to_iff.trans (eval_colorCell ..)
  rw [vertexTest, ord_dia, Finset.mem_image]
  constructor
  · rintro ⟨y, hzy, hb⟩
    obtain ⟨u, hu⟩ := y.nonempty
    exact ⟨u, hzy.1 hu, (cell u).mp (hb _ (le_endpoint hu))⟩
  · rintro ⟨u, hu, hc⟩
    exact ⟨endpoint u, le_endpoint hu, fun t ht => endpoint_only ht ▸ (cell u).mpr hc⟩

def guardIndex (r : World) := r.Y.sup id + 2

def guard (r : World) (e : Finset ℕ) :=
  conj (profile r.Y e (vertexTest r)) (atom (guardIndex r))

theorem sat_guard (r : World) {e : Finset ℕ} (he : e ⊆ r.Y) (V : Model) (z : World) :
    orderSat V z (guard r e) ↔ z.Y.image (color r V) = e ∧ V (guardIndex r) z := by
  have sub : z.Y.image (color r V) ⊆ r.Y := Finset.image_subset_iff.mpr fun u _ => color_mem r V u
  rw [guard, ord_conj, sat_profile _ _ _ he sub (fun i _ => sat_vertexTest r V z i)]
  rfl

def edgeTest (r : World) (e : Finset ℕ) : Formula := (cycleTest (guard r e) (atom 0)).dia

/-- At a representing source edge, the exact target colors are guarded at
both labels, and no guarded point lies at a strictly smaller coordinate. -/
def Represents (r : World) (V : Model) (h e : Finset ℕ) : Prop :=
  ∃ x : World, x.Y = h ∧ x.H = {h} ∧ GuardedCluster V (guard r e) (atom 0) x

theorem represented_colors {r : World} {V : Model} {h e : Finset ℕ}
    (he : e ⊆ r.Y) (rep : Represents r V h e) : h.image (color r V) = e := by
  obtain ⟨x, hx, _, hm⟩ := rep
  obtain ⟨t, hxt, htx, ht, _⟩ := hm.both true
  simpa only [(coords_of_mutual htx hxt).1, hx] using ((sat_guard r he V t).mp ht).1

theorem represented_bits {r : World} {V : Model} {h e : Finset ℕ}
    (rep : Represents r V h e) (b : Bool) :
    ∃ t : World, t.Y = h ∧ t.H = {h} ∧ (V 0 t ↔ b = true) := by
  obtain ⟨x, hy, hh, hm⟩ := rep
  obtain ⟨t, hxt, htx, _, hb⟩ := hm.both b
  obtain ⟨ey, eh⟩ := coords_of_mutual htx hxt
  exact ⟨t, ey.trans hy, eh.trans hh, hb⟩

theorem sat_edgeTest (r : World) (V : Model) (z : World) (e : Finset ℕ) :
    orderSat V z (edgeTest r e) ↔ ∃ h ∈ z.H, Represents r V h e := by
  have fin : (Set.Ici z).Finite := @Set.toFinite _ _ (inferInstance : Finite (Frame z))
  rw [edgeTest, possible_cycle_iff _ _ _ _ fin]
  constructor
  · rintro ⟨x, hx, hm⟩
    have dup := guarded_dup hm
    exact ⟨x.Y, hx.2 (dup ▸ Finset.mem_singleton_self _), x, rfl, dup, hm⟩
  · rintro ⟨h, hh, x, rfl, hx, hm⟩
    exact ⟨x, ⟨(z.edges _ hh).2, hx ▸ Finset.singleton_subset_iff.mpr hh⟩, hm⟩

end
end McKinsey.EdgeCluster
