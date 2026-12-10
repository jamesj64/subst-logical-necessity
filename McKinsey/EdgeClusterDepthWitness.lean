module

public import McKinsey.EdgeClusterDepthMap
public import McKinsey.EdgeClusterWitness
public import McKinsey.OptimalDepth

/-! The endpoint marker realizes the shallow certificates in the identity
coloring. Consequently all possibilities of the edge logic have witnesses of
depth at most three, and the Grzegorczyk example makes the bound sharp. -/

@[expose] public section
namespace McKinsey.EdgeCluster.DepthThree
open Formula
open ClusterSize (ord_all ord_any ord_conj ord_dia)
noncomputable section
open Classical

private def fixture (r : World) : Model := fun p z =>
  if p = 0 then z.bit = true
  else if p = guardIndex r then z.H.Nonempty
  else if p = markerIndex r then ∃ u, z = endpoint u
  else z.Y = {p - 1}

private theorem fixture_color (r : World) {i : ℕ} (hi : i ∈ r.Y) : color r (fixture r) i = i := by
  apply chooseColor_pure hi
  intro j hj
  have hle : j ≤ r.Y.sup id := Finset.le_sup (f := id) hj
  have ne : j + 1 ≠ guardIndex r := by unfold guardIndex; omega
  have nm : j + 1 ≠ markerIndex r := by unfold markerIndex guardIndex; omega
  simp [fixture, ne, nm, endpoint, eq_comm]

private theorem fixture_guard (r : World) (z : World) :
    fixture r (guardIndex r) z ↔ z.H.Nonempty := by
  have pos : guardIndex r ≠ 0 := by unfold guardIndex; omega
  simp [fixture, pos]

private theorem fixture_marker (r : World) (z : World) :
    fixture r (markerIndex r) z ↔ ∃ u, z = endpoint u := by
  have pos : markerIndex r ≠ 0 := by unfold markerIndex; omega
  have ne : markerIndex r ≠ guardIndex r := by unfold markerIndex; omega
  simp [fixture, pos, ne]

private theorem fixture_mark_endpoint (r : World) {i : ℕ} (hi : i ∈ r.Y) :
    orderSat (fixture r) (endpoint i) (mark r i) := by
  let v := orderSat (fixture r) (endpoint i)
  have hv : IsClassical v := ⟨id, fun _ _ => Iff.rfl⟩
  have cell : v (colorCell r.Y r.nonempty.choose i) := by
    rw [congrFun (classical_determined hv) _]
    exact (eval_colorCell ..).mpr (fixture_color r hi)
  exact (ord_conj ..).mpr ⟨(fixture_marker ..).mpr ⟨i, rfl⟩, cell⟩

private theorem fixture_represents (r : World) {e : Finset ℕ} (he : e ∈ r.H) :
    Represents r (fixture r) e e := by
  obtain ⟨card, sub⟩ := r.edges e he
  let copy := edgePoint e card
  refine ⟨copy false, rfl, rfl, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro t ht hG
      exact edgePoint_return ht ((fixture_guard r t).mp hG)
    · intro b
      have active : (copy b).H.Nonempty := Finset.singleton_nonempty _
      exact ⟨copy b, ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩, ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩,
        (fixture_guard r _).mpr active, by simp [fixture, copy, edgePoint, orderSat]⟩
  · unfold certificate
    apply (ord_conj ..).mpr
    constructor
    · intro t _
      apply (ord_all ..).mpr
      intro i _ hm u hu
      obtain ⟨marker, cell⟩ := (ord_conj ..).mp hm
      obtain ⟨j, rfl⟩ := (fixture_marker r _).mp marker
      rwa [endpoint_only hu]
    · intro t ht hg
      apply (ord_all ..).mpr
      intro i hi
      have ht' := edgePoint_return ht ((fixture_guard r t).mp hg)
      exact (ord_dia ..).mpr ⟨_, ht'.trans (le_endpoint hi), fixture_mark_endpoint r (sub hi)⟩

private theorem eval_possible (a : Assignment) (V : Model) (z : World) {B : Formula}
    (h : orderSat V z B.dia) : eval K a B.dia := by
  obtain ⟨t, _, ht⟩ := (ord_dia ..).mp h
  exact (eval_dia_K ..).mpr ⟨V, t, ht⟩

private theorem eval_root_fiber (r : World) (a : Assignment) (bit : a 0 ↔ r.bit = true) :
    eval K a (fiber r r) := by
  simp only [fiber, eval_conj, eval_profile]
  refine ⟨fun i hi => iff_of_true hi ?_, fun e he => iff_of_true he ?_, ?_⟩
  · apply eval_possible a (fixture r) r
    exact (sat_vertexTest ..).mpr (Finset.mem_image.mpr ⟨i, hi, fixture_color r hi⟩)
  · apply eval_possible a (fixture r) r
    exact (sat_edgeTest r (fixture r) r e he).mpr ⟨e, he, fixture_represents r he⟩
  · split
    · by_cases hb : r.bit = true <;> simp [signed, hb, bit]
    · exact eval_top K a

/-- Replace an atom by the disjunction of its true target worlds' shallow fibers. -/
def witnessSubst (r : World) (M : Model) (p : ℕ) : Formula :=
  letI := Fintype.ofFinite (Frame r)
  anyOf (Finset.univ.filter fun t : Frame r => M p t.val) (fun t => fiber r t.val)

theorem depth_witnessSubst (r : World) (M : Model) (p : ℕ) :
    (witnessSubst r M p).depth ≤ 3 :=
  depth_anyOf_le fun t _ => fiber_depth_le r t.val

private theorem witness_truth (r : World) (M V : Model) (z : World) (A : Formula) :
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

theorem false_instance (a : Assignment) {A : Formula} (h : A ∉ K) :
    ∃ s : ℕ → Formula, (∀ p, (s p).depth ≤ 3) ∧ ¬eval K a (A.subst s) := by
  change ¬∀ (M : Model) (r : World), orderSat M r A at h
  push Not at h
  obtain ⟨M, r, bad⟩ := h
  let b : Assignment := fun _ => r.bit = true
  let s := witnessSubst r M
  have valid : imp (fiber r r) (A.subst s).neg ∈ K := by
    intro V z hg hs
    have root := (sat_fiber r V z r le_rfl).mp hg
    exact bad (root ▸ (witness_truth r M V z A).mp hs)
  have hf : ¬eval K b (A.subst s) := (valid_eval b valid) (eval_root_fiber r b Iff.rfl)
  exact transfer_false_witness (boxedTheory_normal (eval_classical K a) (K_attainable a)) a b
    s (depth_witnessSubst r M) hf

/-- Every true possibility in the edge valuation has a substitution witness of depth at most three. -/
theorem depth_of_witnesses (a : Assignment) (C : Formula) (h : eval K a C.dia) :
    ∃ s : ℕ → Formula, (∀ p, (s p).depth ≤ 3) ∧ eval K a (C.subst s) := by
  change C.neg ∉ K at h
  obtain ⟨s, hd, hs⟩ := false_instance a h
  exact ⟨s, hd, Classical.byContradiction hs⟩

/-- On the one-edge frame, give p exactly one false copy and let its true
twin refute the boxed antecedent of θ(p) at the false copy. -/
theorem grz_atom_not_mem_K (p : ℕ) : (atom p).grz ∉ K := by
  let e : Finset ℕ := {0, 1}
  have card : e.card = 2 := by decide
  let root := edgePoint e card false
  let other := edgePoint e card true
  let V : Model := fun _ z => z ≠ root
  have hro : root ≤ other := ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
  have hor : other ≤ root := ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
  have ne : other ≠ root := by
    intro h
    cases (congrArg World.bit h : true = false)
  intro valid
  have thetaAt (z : World) : orderSat V z (atom p).theta := by
    change (∀ t, z ≤ t → (t ≠ root → ∀ u, t ≤ u → u ≠ root)) → z ≠ root
    rintro step rfl
    exact step other hro ne root hor rfl
  exact valid V root (fun z _ => thetaAt z) rfl

theorem no_depth_two_witness (a : Assignment) (p : ℕ) :
    eval K a (atom p).grz.neg.dia ∧
    ∀ s : ℕ → Formula, (s p).depth ≤ 2 → ¬eval K a ((atom p).grz.neg.subst s) :=
  no_depth_two_witness_of_omits_grz (eval_classical K a) (K_attainable a) p (grz_atom_not_mem_K p)

/-- Three is the least uniform witness-depth bound at every atomic assignment. -/
theorem witness_depth_iff (a : Assignment) (d : ℕ) :
    (∀ C : Formula, eval K a C.dia →
      ∃ s : ℕ → Formula, (∀ p, (s p).depth ≤ d) ∧ eval K a (C.subst s)) ↔ 3 ≤ d := by
  constructor
  · intro bound
    by_contra! small
    obtain ⟨possible, impossible⟩ := no_depth_two_witness a 0
    obtain ⟨s, hd, h⟩ := bound (atom 0).grz.neg possible
    exact impossible s ((hd 0).trans (by omega)) h
  · intro hd C possible
    obtain ⟨s, hs, h⟩ := depth_of_witnesses a C possible
    exact ⟨s, fun p => (hs p).trans hd, h⟩

end
end McKinsey.EdgeCluster.DepthThree
