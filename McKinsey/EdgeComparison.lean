module
public import McKinsey.ClusterFork
public import McKinsey.CycleDetector

/-! The selector formula on the finite-cluster stages and a five-world countermodel.
This module does not assert attainability of the edge-frame class. -/
@[expose] public section
namespace McKinsey.EdgeComparison
open Formula ClusterSize
/-- Selector, permanent color, and polarizing formula, in that order. -/
def separator (s p q : Formula) : Formula :=
  (cycleTest (conj s (twoEndpointColors p)) q).neg

/-- Single-vertex clusters cannot see incompatible permanent colors. This is
the argument of ClusterFork.branching_rigid, whose declaration is private. -/
private theorem rigid {n k : ℕ} {T : Finset (Fin n)} {extra : Fin n → Fin (k+1)}
    {x y : World n k T extra} (V : ℕ → World n k T extra → Prop)
    (p : Formula) (hx : orderSat V x (twoEndpointColors p)) (hxy : x ≤ y) (hyx : y ≤ x) : x = y := by
  have sameV := Finset.Subset.antisymm hyx.1 hxy.1
  have sameA := Finset.Subset.antisymm hyx.2 hxy.2
  have many (i : Fin n) (one : x.vertices = {i}) : False := by
    let tip : World n k T extra := ⟨{i}, ∅, by simp, Finset.empty_subset _, Finset.empty_subset _, 0, by simp⟩
    have seesTip (u : World n k T extra) (hu : x ≤ u) : u ≤ tip := by
      have only : u.vertices = {i} := u.nonempty.subset_singleton_iff.mp (one ▸ hu.1)
      exact ⟨by simp [tip, only], Finset.empty_subset _⟩
    obtain ⟨hp, hn⟩ := (ord_conj ..).mp hx
    obtain ⟨u, hu, hp⟩ := (ord_dia ..).mp hp
    obtain ⟨v, hv, hn⟩ := (ord_dia ..).mp hn
    exact hn _ (seesTip v hv) (hp _ (seesTip u hu))
  have zero (u : World n k T extra) (hu : x.vertices = u.vertices) : u.copy.val = 0 := by
    by_contra hn
    obtain ⟨i, hI, _, _⟩ := u.copy_ok hn
    exact many i (hu.trans hI)
  exact world_ext sameV sameA (Fin.ext ((zero x rfl).trans (zero y sameV).symm))

theorem separator_mem_omega (s p q : Formula) : separator s p q ∈ omegaStage := by
  classical
  intro n k T extra V z hz
  let G := conj s (twoEndpointColors p)
  obtain ⟨hG, hb⟩ := (ord_conj ..).mp hz
  let S : Set (World n k T extra) := {x | z ≤ x ∧ orderSat V x G}
  obtain ⟨x, hx⟩ := (Set.toFinite S).exists_maximal (show S.Nonempty from ⟨z, le_rfl, hG⟩)
  obtain ⟨hzx, hGx⟩ := hx.1
  have fixed (y : World n k T extra) (hxy : x ≤ y) (hGy : orderSat V y G) : x = y :=
    rigid V p ((ord_conj ..).mp hGx).2 hxy (hx.2 (show y ∈ S from ⟨hzx.trans hxy, hGy⟩) hxy)
  obtain ⟨hpos, hneg⟩ := (ord_conj ..).mp (hb x hzx hGx)
  obtain ⟨u, hxu, hu⟩ := (ord_dia ..).mp hpos
  obtain ⟨v, hxv, hv⟩ := (ord_dia ..).mp hneg
  obtain ⟨huG, huq⟩ := (ord_conj ..).mp hu
  obtain ⟨hvG, hvq⟩ := (ord_conj ..).mp hv
  exact hvq ((fixed v hxv hvG) ▸ (fixed u hxu huG).symm ▸ huq)

/-- The coordinate back condition, independently of frame size or the
number of representatives of a target edge. H consists of the marked edges
in the starting coordinate; omitting its unmarked edges is permitted.
For a duplicated target coordinate one chooses a single representative instead,
as in singleton_back below. -/
theorem coordinate_back {v w h e : Type} [DecidableEq v] [DecidableEq w]
    [DecidableEq h] [DecidableEq e] (color : v → w) (label : h → e)
    (ends : h → Finset v) (targetEnds : e → Finset w)
    (Y : Finset v) (H : Finset h) (Z : Finset w) (K : Finset e)
    (allIn : ∀ a ∈ H, ends a ⊆ Y)
    (compatible : ∀ a ∈ H, (ends a).image color = targetEnds (label a))
    (zSub : Z ⊆ Y.image color) (kSub : K ⊆ H.image label)
    (ok : ∀ b ∈ K, targetEnds b ⊆ Z) :
    ∃ Y' ⊆ Y, ∃ H' ⊆ H, Y'.image color = Z ∧ H'.image label = K ∧
       ∀ a ∈ H', ends a ⊆ Y' := by
  classical
  let Y' := Y.filter (fun x => color x ∈ Z)
  let H' := H.filter (fun a => label a ∈ K)
  refine ⟨Y', Finset.filter_subset _ _, H', Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · ext i
    constructor
    · intro hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      exact (Finset.mem_filter.mp hx).2
    · intro hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (zSub hi)
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hi⟩, rfl⟩
  · ext i
    constructor
    · intro hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      exact (Finset.mem_filter.mp hx).2
    · intro hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (kSub hi)
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hi⟩, rfl⟩
  · intro a ha x hx
    obtain ⟨haH, hK⟩ := Finset.mem_filter.mp ha
    have hcolor : color x ∈ targetEnds (label a) := by
      rw [← compatible a haH]
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    exact Finset.mem_filter.mpr ⟨allIn a haH hx, ok _ hK hcolor⟩

/-- A single marked representative suffices for the duplicate-target case. -/
theorem singleton_back {v w h e : Type} [DecidableEq v] [DecidableEq w]
    [DecidableEq h] [DecidableEq e] (color : v → w) (label : h → e)
    (ends : h → Finset v) (targetEnds : e → Finset w)
    (Y : Finset v) (H : Finset h) (b : e)
    (allIn : ∀ a ∈ H, ends a ⊆ Y)
    (compatible : ∀ a ∈ H, (ends a).image color = targetEnds (label a))
    (present : b ∈ H.image label) :
    ∃ a ∈ H, ends a ⊆ Y ∧ (ends a).image color = targetEnds b ∧
      ({a} : Finset h).image label = {b} := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp present
  exact ⟨a, ha, allIn _ ha, compatible _ ha, by simp⟩

#print axioms coordinate_back
#print axioms singleton_back

namespace Five
/-- 0,1 = endpoints; 2 = passive pair; 3,4 = active copies. -/
abbrev W := Fin 5
def R (w t : W) : Prop := 3 ≤ w.val ∨ (w.val = 2 ∧ t.val ≤ 2) ∨ w = t
@[instance_reducible] def edgeLE : LE W := ⟨R⟩
abbrev Holds := @orderSat W edgeLE
def color (p : ℕ) (w : W) : Prop :=
  if p = 0 then 3 ≤ w.val else if p = 1 then w.val = 0 else w.val = 4
private def decHolds (w : W) (A : Formula) : Decidable (Holds color w A) :=
  match A with
  | .atom p => by dsimp [Holds, orderSat, color]; split <;> first | split <;> infer_instance | infer_instance
  | .bot => inferInstanceAs (Decidable False)
  | .imp A B =>
    letI := decHolds w A
    letI := decHolds w B
    inferInstanceAs (Decidable (Holds color w A → Holds color w B))
  | .box A =>
    letI (t : W) : Decidable (Holds color t A) := decHolds t A
    letI (t : W) : Decidable (R w t) := by unfold R; infer_instance
    inferInstanceAs (Decidable (∀ t : W, R w t → Holds color t A))
theorem preorder_laws : (∀ w : W, R w w) ∧ (∀ x y z : W, R x y → R y z → R x z) := by
  unfold R; decide
theorem both_roots_refute :
    ¬ Holds color 3 (separator (atom 0) (atom 1) (atom 2)) ∧
    ¬ Holds color 4 (separator (atom 0) (atom 1) (atom 2)) := by
  let := decHolds 3 (separator (atom 0) (atom 1) (atom 2))
  let := decHolds 4 (separator (atom 0) (atom 1) (atom 2))
  decide
end Five
#print axioms separator_mem_omega
#print axioms Five.both_roots_refute
end McKinsey.EdgeComparison
