module

public import McKinsey.ClusterAmalgamation
public import McKinsey.ClusterEncoding

/-! Realizing the positive coordinate descriptions at the canonical valuation. -/

@[expose] public section

namespace McKinsey.ClusterSize
open Formula

variable {nt qt : ℕ} {Tt : Finset (Fin nt)} {capacity : Fin nt → Fin (qt+1)}

/-- The endpoint model realizes any chosen color with a one-hot selector row. -/
theorem eval_clusterP (bound : Option ℕ) (a : Assignment) (m : ℕ)
    (r : World nt qt Tt capacity) {i : Fin nt} (hi : i ∈ r.vertices) :
    eval (boundLogic bound) a (clusterP m r i) := by
  let V (p : ℕ) (_ : World 1 0 ∅ (fun _ => 0)) : Prop := p = m + i.val
  let z : World 1 0 ∅ (fun _ => 0) := sourceEndpoint 0
  have ok : AllowedExtras bound (∅ : Finset (Fin 1)) (fun _ => (0 : Fin 1)) := by
    cases bound <;> simp [AllowedExtras]
  apply (eval_dia_boundLogic bound a (selectorCell m r i).box).mpr
  refine ⟨_, _, _, _, ok, V, z, ?_⟩
  intro y _
  exact selectorCell_onehot m r V y hi (fun j => by simp [V, Fin.ext_iff])

/-- All copies realize their label cell at the marked singleton, while the
endpoint carries the requested color. The same model works for every finite
bound admitting m copies and for the unbounded class. -/
theorem eval_clusterQ {bound : Option ℕ} (a : Assignment) {m : ℕ} (hm : 0 < m)
    (hkm : ∀ k, bound = some k → m ≤ k)
    (r : World nt qt Tt capacity) {i : Fin nt} (hi : i ∈ r.vertices) :
    eval (boundLogic bound) a (clusterQ m r i) := by
  have ok : AllowedExtras bound Finset.univ (fixtureExtra m) := by
    cases bound with
    | none => trivial
    | some k => exact fun u _ => lt_of_lt_of_le (fixture_bound hm u) (hkm k rfl)
  let j : Fin m := ⟨0, hm⟩
  let V := fixtureModel m i.val
  let z := fixtureCopy j
  apply (eval_dia_boundLogic bound a (conj (clusterD m r i) (detector m))).mpr
  refine ⟨_, _, _, _, ok, V, z, (ord_conj ..).mpr ⟨(sat_clusterD ..).mpr ?_, fixture_detector hm i.val j⟩⟩
  intro u _
  apply clusterColor_onehot m r V u hi
  intro l
  simpa only [Nat.add_left_cancel_iff, Fin.ext_iff] using fixture_endpoint m i.val (m+l.val) u

end McKinsey.ClusterSize
