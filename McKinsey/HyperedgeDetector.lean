module

public import McKinsey.HyperedgeFrame
public import McKinsey.Encoding

/-! Depth-three tests for a represented hyperedge. The vertex-color partition,
the guard and marker, and the copy selectors use disjoint propositional letters.
The boxed coverage clause is essential when a source edge has more vertices
than the target edge. -/

@[expose] public section
namespace McKinsey.Hyperedge
open Formula
open ClusterSize (ord_conj ord_dia ord_any ord_all)
noncomputable section
open Classical

variable {sourceRank targetRank : ℕ} {targetCap sourceCap : Capacity}

def vertexCell (r : World targetRank targetCap) (i : ℕ) : Formula :=
  colorCell r.Y r.nonempty.choose i

def color (r : World targetRank targetCap) (V : Model sourceRank sourceCap) (u : ℕ) : ℕ :=
  chooseColor r.Y r.nonempty.choose (fun p => V p (endpoint u))

theorem color_mem (r : World targetRank targetCap) (V : Model sourceRank sourceCap) (u : ℕ) :
    color r V u ∈ r.Y := chooseColor_mem r.nonempty.choose_spec _

theorem sat_vertexCell (r : World targetRank targetCap) (V : Model sourceRank sourceCap)
    (z : World sourceRank sourceCap) (i : ℕ) :
    orderSat V z (vertexCell r i) ↔
      chooseColor r.Y r.nonempty.choose (fun p => V p z) = i := by
  let v := orderSat V z
  have hv : IsClassical v := ⟨id, fun _ _ => Iff.rfl⟩
  exact (congrFun (classical_determined hv) _).to_iff.trans (eval_colorCell ..)

def vertexTest (r : World targetRank targetCap) (i : ℕ) : Formula := (vertexCell r i).box.dia

theorem sat_vertexTest (r : World targetRank targetCap) (V : Model sourceRank sourceCap)
    (z : World sourceRank sourceCap) (i : ℕ) :
    orderSat V z (vertexTest r i) ↔ i ∈ z.Y.image (color r V) := by
  rw [vertexTest, ord_dia, Finset.mem_image]
  constructor
  · rintro ⟨y, hzy, hb⟩
    obtain ⟨u, hu⟩ := y.nonempty
    exact ⟨u, hzy.1 hu, (sat_vertexCell ..).mp (hb _ (le_endpoint hu))⟩
  · rintro ⟨u, hu, hc⟩
    exact ⟨endpoint u, le_endpoint hu, fun t ht => endpoint_only ht ▸ (sat_vertexCell ..).mpr hc⟩

@[simp] theorem depth_vertexCell (r : World targetRank targetCap) (i : ℕ) :
    (vertexCell r i).depth = 0 := depth_colorCell ..

@[simp] theorem depth_vertexTest (r : World targetRank targetCap) (i : ℕ) :
    (vertexTest r i).depth = 2 := by simp [vertexTest, depth]

def guardIndex (r : World targetRank targetCap) := r.Y.sup id + 2
def markerIndex (r : World targetRank targetCap) := guardIndex r + 1
def labelBase (r : World targetRank targetCap) := markerIndex r + 1

def copyPick (r : World targetRank targetCap) (e : Finset ℕ) (a : Assignment) : ℕ :=
  chooseColor (Finset.range (targetCap e + 2)) 0 (fun p => a (labelBase r + p))

def copyCode (r : World targetRank targetCap) (V : Model sourceRank sourceCap) (e : Finset ℕ)
    (z : World sourceRank sourceCap) := copyPick r e (fun p => V p z)

theorem copyCode_lt (r : World targetRank targetCap) (V : Model sourceRank sourceCap) (e : Finset ℕ)
    (z : World sourceRank sourceCap) : copyCode r V e z < targetCap e + 2 :=
  Finset.mem_range.mp (chooseColor_mem (Finset.mem_range.mpr (by omega : 0 < targetCap e + 2)) _)

def copyCell (r : World targetRank targetCap) (e : Finset ℕ) (j : ℕ) : Formula :=
  (colorCell (Finset.range (targetCap e + 2)) 0 j).subst (fun p => atom (labelBase r + p))

private theorem classical_copyCell (r : World targetRank targetCap) (e : Finset ℕ) (j : ℕ)
    (v : Formula → Prop) (hv : IsClassical v) :
    v (copyCell r e j) ↔ copyPick r e (atoms v) = j := by
  let w : Formula → Prop := fun B => v (B.subst (fun p => atom (labelBase r + p)))
  have hw : IsClassical w := ⟨hv.1, fun _ _ => hv.2 ..⟩
  exact (congrFun (classical_determined hw) _).to_iff.trans (eval_colorCell ..)

theorem sat_copyCell (r : World targetRank targetCap) (V : Model sourceRank sourceCap) (e : Finset ℕ)
    (z : World sourceRank sourceCap) (j : ℕ) :
    orderSat V z (copyCell r e j) ↔ copyCode r V e z = j :=
  classical_copyCell r e j (orderSat V z) ⟨id, fun _ _ => Iff.rfl⟩

theorem eval_copyCell (r : World targetRank targetCap) (Γ : Logic) (a : Assignment)
    (e : Finset ℕ) (j : ℕ) : eval Γ a (copyCell r e j) ↔ copyPick r e a = j :=
  classical_copyCell r e j _ (eval_classical Γ a)

theorem copyCell_depth (r : World targetRank targetCap) (e : Finset ℕ) (j : ℕ) :
    (copyCell r e j).depth = 0 := by
  have renameDepth (A : Formula) : (A.subst (fun p => atom (labelBase r + p))).depth = A.depth := by
    induction A <;> simp [subst, depth, *]
  exact (renameDepth _).trans (depth_colorCell ..)

def mark (r : World targetRank targetCap) (i : ℕ) : Formula :=
  conj (atom (markerIndex r)) (vertexCell r i)

/-- A shared guard must recur in every one of the target edge's copy cells. -/
def recurrence (r : World targetRank targetCap) (e : Finset ℕ) : Formula :=
  conj (atom (guardIndex r)) (box (imp (atom (guardIndex r))
    (allOf (Finset.range (targetCap e + 2)) fun j =>
      (conj (atom (guardIndex r)) (copyCell r e j)).dia)))

/-- Coverage, reliability of the markers, and a marker of every requested
color below every guarded world. All three clauses are hereditary. -/
def certificate (r : World targetRank targetCap) (e : Finset ℕ) : Formula :=
  conj (box (anyOf e (vertexCell r)))
    (conj (box (allOf e fun i => imp (mark r i) (vertexCell r i).box))
      (box (imp (atom (guardIndex r)) (allOf e fun i => (mark r i).dia))))

def edgeTest (r : World targetRank targetCap) (e : Finset ℕ) : Formula :=
  (conj (recurrence r e) (certificate r e)).dia

theorem sat_recurrence (r : World targetRank targetCap) (V : Model sourceRank sourceCap)
    (e : Finset ℕ) (z : World sourceRank sourceCap) :
    orderSat V z (recurrence r e) ↔ V (guardIndex r) z ∧
      ∀ y, z ≤ y → V (guardIndex r) y → ∀ j : Fin (targetCap e+2),
        ∃ t, y ≤ t ∧ V (guardIndex r) t ∧ copyCode r V e t = j.val := by
  rw [recurrence, ord_conj]
  apply and_congr_right'
  constructor
  · intro h y hy gy j
    have hd := (ord_all ..).mp (h y hy gy) j.val (Finset.mem_range.mpr j.isLt)
    obtain ⟨t, hyt, both⟩ := (ord_dia ..).mp hd
    obtain ⟨gt, code⟩ := (ord_conj ..).mp both
    exact ⟨t, hyt, gt, (sat_copyCell ..).mp code⟩
  · intro h y hy gy
    apply (ord_all ..).mpr
    intro j hj
    obtain ⟨t, hyt, gt, code⟩ := h y hy gy ⟨j, Finset.mem_range.mp hj⟩
    exact (ord_dia ..).mpr ⟨t, hyt, (ord_conj ..).mpr ⟨gt, (sat_copyCell ..).mpr code⟩⟩

theorem certificate_mono {r : World targetRank targetCap} {V : Model sourceRank sourceCap}
    {e : Finset ℕ} {x y : World sourceRank sourceCap} (hxy : x ≤ y)
    (hx : orderSat V x (certificate r e)) : orderSat V y (certificate r e) := by
  obtain ⟨coverage, rest⟩ := (ord_conj ..).mp hx
  obtain ⟨reliable, reach⟩ := (ord_conj ..).mp rest
  exact (ord_conj ..).mpr ⟨fun t ht => coverage t (hxy.trans ht),
    (ord_conj ..).mpr ⟨fun t ht => reliable t (hxy.trans ht), fun t ht => reach t (hxy.trans ht)⟩⟩

structure Guarded (r : World targetRank targetCap) (V : Model sourceRank sourceCap)
    (e : Finset ℕ) (x : World sourceRank sourceCap) : Prop where
  minimal : ∀ t, x ≤ t → V (guardIndex r) t → t ≤ x
  labels : ∀ j : Fin (targetCap e + 2), ∃ t, x ≤ t ∧ t ≤ x ∧
    V (guardIndex r) t ∧ copyCode r V e t = j.val

def Represents (r : World targetRank targetCap) (V : Model sourceRank sourceCap) (h e : Finset ℕ) : Prop :=
  ∃ x : World sourceRank sourceCap, x.Y = h ∧ x.H = {h} ∧
    Guarded r V e x ∧ orderSat V x (certificate r e)

private theorem guarded_elementary {r : World targetRank targetCap} {V : Model sourceRank sourceCap}
    {e : Finset ℕ} {x : World sourceRank sourceCap} (g : Guarded r V e x) : x.H = {x.Y} := by
  by_contra hd
  have rigid (t : World sourceRank sourceCap) (hx : x ≤ t) (ht : t ≤ x) : t = x := by
    obtain ⟨ey, eh⟩ := coords_of_mutual ht hx
    have h₀ : t.copy = 0 := by
      by_contra hn
      exact hd (ey ▸ eh ▸ t.copy_ok hn)
    have h₁ : x.copy = 0 := by
      by_contra hn
      exact hd (x.copy_ok hn)
    exact world_ext ey eh (h₀.trans h₁.symm)
  obtain ⟨a, hxa, hax, _, ha⟩ := g.labels ⟨0, by omega⟩
  obtain ⟨b, hxb, hbx, _, hb⟩ := g.labels ⟨1, by omega⟩
  rw [rigid a hxa hax] at ha
  rw [rigid b hxb hbx] at hb
  exact Nat.zero_ne_one (ha.symm.trans hb)

theorem represented_colors {r : World targetRank targetCap} {V : Model sourceRank sourceCap}
    {h e : Finset ℕ} (_he : e ∈ r.H) (rep : Represents r V h e) : h.image (color r V) = e := by
  obtain ⟨x, rfl, _, g, cert⟩ := rep
  obtain ⟨coverage, rest⟩ := (ord_conj ..).mp cert
  obtain ⟨reliable, reach⟩ := (ord_conj ..).mp rest
  apply Finset.Subset.antisymm
  · intro i hi
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨k, hk, cell⟩ := (ord_any ..).mp (coverage (endpoint u) (le_endpoint hu))
    have ec : color r V u = k := (sat_vertexCell ..).mp cell
    exact ec.symm ▸ hk
  · intro i hi
    obtain ⟨y, hxy, _, gy, _⟩ := g.labels ⟨0, by omega⟩
    obtain ⟨t, hyt, marked⟩ := (ord_dia ..).mp ((ord_all ..).mp (reach y hxy gy) i hi)
    obtain ⟨u, hu⟩ := t.nonempty
    have cell := (ord_all ..).mp (reliable t (hxy.trans hyt)) i hi marked
      (endpoint u) (le_endpoint hu)
    exact Finset.mem_image.mpr ⟨u, (hxy.trans hyt).1 hu, (sat_vertexCell ..).mp cell⟩

theorem represented_labels {r : World targetRank targetCap} {V : Model sourceRank sourceCap}
    {h e : Finset ℕ} (rep : Represents r V h e) (j : Fin (targetCap e + 2)) :
    ∃ t : World sourceRank sourceCap, t.Y = h ∧ t.H = {h} ∧ copyCode r V e t = j.val := by
  obtain ⟨x, hy, hh, g, _⟩ := rep
  obtain ⟨t, hxt, htx, _, hl⟩ := g.labels j
  obtain ⟨v, ed⟩ := coords_of_mutual htx hxt
  exact ⟨t, v.trans hy, ed.trans hh, hl⟩

theorem sat_edgeTest (r : World targetRank targetCap) (V : Model sourceRank sourceCap)
    (z : World sourceRank sourceCap) (e : Finset ℕ) (_he : e ∈ r.H) :
    orderSat V z (edgeTest r e) ↔ ∃ h ∈ z.H, Represents r V h e := by
  constructor
  · intro test
    obtain ⟨w, hzw, hw⟩ := (ord_dia ..).mp test
    obtain ⟨recurs, cert⟩ := (ord_conj ..).mp hw
    obtain ⟨gw, next⟩ := (sat_recurrence ..).mp recurs
    let S : Set (World sourceRank sourceCap) := {y | w ≤ y ∧ V (guardIndex r) y}
    have fin : S.Finite :=
      (@Set.toFinite _ (Set.Ici w) (inferInstance : Finite (Frame w))).subset fun _ h => h.1
    obtain ⟨x, hx⟩ := fin.exists_maximal (show S.Nonempty from ⟨w, le_rfl, gw⟩)
    obtain ⟨hwx, gx⟩ := hx.1
    have ret (t) (hxt : x ≤ t) (gt : V (guardIndex r) t) : t ≤ x :=
      hx.2 (show t ∈ S from ⟨hwx.trans hxt, gt⟩) hxt
    have cluster : Guarded r V e x := by
      refine ⟨ret, fun j => ?_⟩
      obtain ⟨t, hxt, gt, hl⟩ := next x hwx gx j
      exact ⟨t, hxt, ret _ hxt gt, gt, hl⟩
    have dup := guarded_elementary cluster
    exact ⟨x.Y, (hzw.trans hwx).2 (dup ▸ Finset.mem_singleton_self _),
      x, rfl, dup, cluster, certificate_mono hwx cert⟩
  · rintro ⟨h, hh, x, rfl, hx, g, cert⟩
    have hzx : z ≤ x := ⟨(z.edges _ hh).2.2, hx ▸ Finset.singleton_subset_iff.mpr hh⟩
    obtain ⟨w, hxw, _, gw, _⟩ := g.labels ⟨0, by omega⟩
    refine (ord_dia ..).mpr ⟨w, hzx.trans hxw, (ord_conj ..).mpr
      ⟨(sat_recurrence ..).mpr ⟨gw, ?_⟩, certificate_mono hxw cert⟩⟩
    intro y hwy gy j
    obtain ⟨v, hxv, _, gv, hl⟩ := g.labels j
    exact ⟨v, (g.minimal _ (hxw.trans hwy) gy).trans hxv, gv, hl⟩

theorem edgeTest_depth_le (r : World targetRank targetCap) (e : Finset ℕ) :
    (edgeTest r e).depth ≤ 3 := by
  have mk (i : ℕ) : (mark r i).depth = 0 := by simp [mark, depth]
  have labels : (allOf (Finset.range (targetCap e + 2)) fun j =>
      (conj (atom (guardIndex r)) (copyCell r e j)).dia).depth ≤ 1 :=
    depth_allOf_le fun j _ => by simp [copyCell_depth, depth]
  have cov : (anyOf e (vertexCell r)).depth ≤ 0 :=
    depth_anyOf_le fun i _ => (depth_vertexCell r i).le
  have rel : (allOf e fun i => imp (mark r i) (vertexCell r i).box).depth ≤ 1 :=
    depth_allOf_le fun i _ => by simp [mk, depth]
  have push : (allOf e fun i => (mark r i).dia).depth ≤ 1 :=
    depth_allOf_le fun i _ => by simp [mk]
  simp only [edgeTest, depth_dia, depth_conj, recurrence, certificate, depth]
  omega

end
end McKinsey.Hyperedge
