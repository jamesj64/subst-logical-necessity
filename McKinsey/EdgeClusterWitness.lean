module

public import McKinsey.EdgeClusterAmalgamation
public import McKinsey.EdgeClusterMap
public import McKinsey.Assignment

/-! The identity coloring realizes every positive test for the target root.
Substitution by the definable fibers then refutes every formula outside K
at a canonical evaluation. -/

@[expose] public section
namespace McKinsey.EdgeCluster
open Formula
open ClusterSize (ord_any ord_dia)
noncomputable section
open Classical

/-- In this model the endpoints select their own names. The guard is
enabled at active coordinates, and the copy letter reads the actual bit. -/
private def fixture (r : World) : Model := fun p z =>
  if p = 0 then z.bit = true else if p = guardIndex r then z.H.Nonempty else z.Y = {p - 1}

private theorem fixture_color (r : World) {i : ℕ} (hi : i ∈ r.Y) : color r (fixture r) i = i := by
  apply chooseColor_pure hi
  intro j hj
  have hle : j ≤ r.Y.sup id := Finset.le_sup (f := id) hj
  have ne : j + 1 ≠ guardIndex r := by unfold guardIndex; omega
  simp [fixture, ne, endpoint, eq_comm]

private theorem fixture_guard (r : World) (z : World) : fixture r (guardIndex r) z ↔ z.H.Nonempty := by
  have pos : guardIndex r ≠ 0 := by unfold guardIndex; omega
  simp [fixture, pos]

private theorem fixture_represents (r : World) {e : Finset ℕ} (he : e ∈ r.H) :
    Represents r (fixture r) e e := by
  obtain ⟨card, sub⟩ := r.edges e he
  have colors : e.image (color r (fixture r)) = e := calc
    _ = e.image id := Finset.image_congr fun i hi => fixture_color r (sub hi)
    _ = e := Finset.image_id
  let copy := edgePoint e card
  refine ⟨copy false, rfl, rfl, ?_, ?_⟩
  · intro t ht hG
    exact edgePoint_return ht ((fixture_guard r t).mp ((sat_guard r sub _ t).mp hG).2)
  · intro b
    have active : (copy b).H.Nonempty := Finset.singleton_nonempty _
    exact ⟨copy b, ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩, ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩,
      (sat_guard r sub _ _).mpr ⟨colors, (fixture_guard r _).mpr active⟩, by simp [fixture, copy, edgePoint, orderSat]⟩

private theorem eval_possible (a : Assignment) (V : Model) (z : World) {B : Formula}
    (h : orderSat V z B.dia) : eval K a B.dia := by
  obtain ⟨t, _, ht⟩ := (ord_dia ..).mp h
  exact (eval_dia_K ..).mpr ⟨V, t, ht⟩

theorem eval_root_fiber (r : World) (a : Assignment) (bit : a 0 ↔ r.bit = true) :
    eval K a (fiber r r) := by
  simp only [fiber, eval_conj, eval_profile]
  refine ⟨fun i hi => iff_of_true hi ?_, fun e he => iff_of_true he ?_, ?_⟩
  · apply eval_possible a (fixture r) r
    exact (sat_vertexTest ..).mpr (Finset.mem_image.mpr ⟨i, hi, fixture_color r hi⟩)
  · apply eval_possible a (fixture r) r
    exact (sat_edgeTest ..).mpr ⟨e, he, fixture_represents r he⟩
  · split
    · by_cases hb : r.bit = true <;> simp [signed, hb, bit]
    · exact eval_top K a

/-- Replace an atom by the disjunction of its true target worlds' fibers. -/
def witnessSubst (r : World) (M : Model) (p : ℕ) : Formula :=
  letI := Fintype.ofFinite (Frame r)
  anyOf (Finset.univ.filter fun t : Frame r => M p t.val) (fun t => fiber r t.val)

theorem witness_truth (r : World) (M V : Model) (z : World) (A : Formula) :
    orderSat V z (A.subst (witnessSubst r M)) ↔ orderSat M (encodedMap r V z) A := by
  apply map_subst_truth V M (encodedMap r V) (witnessSubst r M)
    (fun {_ _} h => encodedMap_forth r V h) (fun {_ _} h => encodedMap_back r V h) _ A z
  intro p y
  simp only [witnessSubst, ord_any, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, ht, hf⟩
    rwa [(sat_fiber r V y t.val t.property).mp hf]
  · intro ht
    have hr := encodedMap_range r V y
    exact ⟨⟨_, hr⟩, ht, (sat_fiber r V y _ hr).mpr rfl⟩

/-- Choosing the copy letter to agree with the falsifying root gives a
counterinstance at one assignment. The fixed-point criterion then supplies
the McKinsey biconditional at every prescribed assignment. -/
theorem K_fixed : metaLogic K = K := by
  ext A
  constructor
  · intro hall
    by_contra hn
    change ¬∀ (M : Model) (r : World), orderSat M r A at hn
    push Not at hn
    obtain ⟨M, r, bad⟩ := hn
    let a : Assignment := fun _ => r.bit = true
    let s := witnessSubst r M
    have valid : imp (fiber r r) (A.subst s).neg ∈ K := by
      intro V z hg hs
      have root := (sat_fiber r V z r le_rfl).mp hg
      exact bad (root ▸ (witness_truth r M V z A).mp hs)
    exact valid_eval a valid (eval_root_fiber r a Iff.rfl) (hall _ (eval_classical K a) rfl s)
  · intro h v hc hv s
    have eq := classical_determined hc
    rw [hv] at eq
    rw [eq]
    exact valid_eval _ (K_subst h s)

/-- The edge-frame logic is attainable over every atomic assignment. -/
theorem K_attainable (a : Assignment) : IsMcKinsey (eval K a) :=
  fixed_iff_every_assignment.mp K_fixed a

end
end McKinsey.EdgeCluster
