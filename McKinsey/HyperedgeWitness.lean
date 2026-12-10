module

public import McKinsey.HyperedgeMap
public import McKinsey.HyperedgeAmalgamation
public import McKinsey.Assignment

/-! On the identity model the ordinary color of a world is a vertex it
contains; only endpoints are certified, and just the elementary copies of any
one edge are used for its recurrence. This realizes all positive tests at the
canonical evaluation, and the definable fibers give the counterinstances. -/

@[expose] public section
namespace McKinsey.Hyperedge
open Formula
open ClusterSize (ord_all ord_any ord_conj ord_dia)
noncomputable section
open Classical
variable {rank sourceRank : ℕ} {T S : Capacity}

/-- One-hot rows for the two independent propositional partitions. -/
private def fixture (r : World rank T) : Model rank T := fun p z =>
  if p = guardIndex r then z.H.Nonempty
  else if p = markerIndex r then ∃ i, z = endpoint i
  else if labelBase r < p then p = labelBase r + (z.copy + 1)
  else p = z.nonempty.choose + 1

private theorem fixture_pick_vertex (r : World rank T) (z : World rank T)
    (hi : z.nonempty.choose ∈ r.Y) :
    chooseColor r.Y r.nonempty.choose (fun p => fixture r p z) = z.nonempty.choose := by
  apply chooseColor_pure hi
  intro j hj
  have lo : j ≤ r.Y.sup id := Finset.le_sup (f := id) hj
  have lt : j + 1 < guardIndex r := by unfold guardIndex; omega
  have gm : guardIndex r < markerIndex r := by unfold markerIndex; omega
  have ml : markerIndex r < labelBase r := by unfold labelBase; omega
  have diff : j + 1 ≠ markerIndex r := by omega
  have low : ¬labelBase r < j+1 := by omega
  simp [fixture, lt.ne, diff, low]

private theorem endpoint_vertex (i : ℕ) :
    (endpoint (rank := rank) (cap := T) i).nonempty.choose = i :=
  Finset.mem_singleton.mp ((endpoint (rank := rank) (cap := T) i).nonempty.choose_spec)

private theorem fixture_color (r : World rank T) {i : ℕ} (hi : i ∈ r.Y) :
    color r (fixture r) i = i := by
  change chooseColor r.Y r.nonempty.choose (fun p => fixture r p (endpoint i)) = i
  have eq := endpoint_vertex (rank := rank) (T := T) i
  exact (fixture_pick_vertex r (endpoint i) (eq.symm ▸ hi)).trans eq

private theorem fixture_code (r : World rank T) (e : Finset ℕ) (z : World rank T)
    (hj : z.copy < T e + 2) : copyCode r (fixture r) e z = z.copy := by
  apply chooseColor_pure (Finset.mem_range.mpr hj)
  intro j _
  have gm : guardIndex r < markerIndex r := by unfold markerIndex; omega
  have ml : markerIndex r < labelBase r := by unfold labelBase; omega
  have hg : labelBase r + (j+1) ≠ guardIndex r := by omega
  have hm : labelBase r + (j+1) ≠ markerIndex r := by omega
  simp [fixture, hg, hm]

private theorem fixture_guard (r : World rank T) (z : World rank T) :
    fixture r (guardIndex r) z ↔ z.H.Nonempty := by simp [fixture]

private theorem fixture_marker (r : World rank T) (z : World rank T) :
    fixture r (markerIndex r) z ↔ ∃ u, z = endpoint u := by
  have ne : markerIndex r ≠ guardIndex r := by unfold markerIndex; omega
  simp [fixture, ne]

private theorem fixture_vertexCell (r : World rank T) (z : World rank T)
    (hz : z.nonempty.choose ∈ r.Y) :
    orderSat (fixture r) z (vertexCell r z.nonempty.choose) :=
  (sat_vertexCell ..).mpr (fixture_pick_vertex r z hz)

private theorem fixture_mark_endpoint (r : World rank T) {i : ℕ} (hi : i ∈ r.Y) :
    orderSat (fixture r) (endpoint i) (mark r i) := by
  have eq := endpoint_vertex (rank := rank) (T := T) i
  have sat := fixture_vertexCell r (endpoint i) (eq.symm ▸ hi)
  rw [eq] at sat
  exact (ord_conj ..).mpr ⟨(fixture_marker ..).mpr ⟨i, rfl⟩, sat⟩

private theorem fixture_represents (r : World rank T) {e : Finset ℕ} (he : e ∈ r.H) :
    Represents r (fixture r) e e := by
  obtain ⟨ne, card, sub⟩ := r.edges e he
  let pt (j : Fin (T e + 2)) : World rank T := edgePoint e ne card j
  let zero : Fin (T e + 2) := ⟨0, by omega⟩
  refine ⟨pt zero, rfl, rfl, ?_, ?_⟩
  · constructor
    · intro t ht hg
      exact edgePoint_return ht ((fixture_guard r t).mp hg)
    · intro j
      have active : (pt j).H.Nonempty := Finset.singleton_nonempty _
      exact ⟨pt j, ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩,
        ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩, (fixture_guard r _).mpr active,
        fixture_code r e (pt j) j.isLt⟩
  · unfold certificate
    apply (ord_conj ..).mpr
    refine ⟨?_, (ord_conj ..).mpr ⟨?_, ?_⟩⟩
    · intro t ht
      have mem : t.nonempty.choose ∈ e := ht.1 t.nonempty.choose_spec
      exact (ord_any ..).mpr ⟨_, mem, fixture_vertexCell r t (sub mem)⟩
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

private theorem eval_possible (a : Assignment) (V : Model rank T) (z : World rank T)
    {B : Formula} (h : orderSat V z B.dia) : eval (H rank) a B.dia := by
  obtain ⟨t, _, ht⟩ := (ord_dia ..).mp h
  exact (eval_dia_H ..).mpr ⟨T, V, t, ht⟩

private theorem eval_root_fiber (r : World rank T) (Γ : Logic) (cover : Γ ⊆ H rank) :
    eval Γ (fun p => fixture r p r) (fiber r r) := by
  have possible (V : Model rank T) (z : World rank T) {B : Formula}
      (h : orderSat V z B.dia) : eval Γ (fun p => fixture r p r) B.dia := by
    have valid := eval_possible (fun p => fixture r p r) V z h
    change B.neg ∉ Γ
    exact fun hb => valid (cover hb)
  simp only [fiber, eval_conj, EdgeCluster.eval_profile]
  refine ⟨fun i hi => iff_of_true hi ?_, fun e he => iff_of_true he ?_, ?_⟩
  · apply possible (fixture r) r
    exact (sat_vertexTest ..).mpr (Finset.mem_image.mpr ⟨i, hi, fixture_color r hi⟩)
  · apply possible (fixture r) r
    exact (sat_edgeTest r (fixture r) r e he).mpr ⟨e, he, fixture_represents r he⟩
  · split
    · exact (eval_copyCell ..).mpr (fixture_code r r.Y r r.copy_lt)
    · exact eval_top _ _

/-- Any theory contained in the target class recognizes the positive root
tests at some atomic assignment. This applies also to the unrestricted rank
class, for which source frames and the finite target may have different ranks. -/
theorem designated_fiber (r : World rank T) (Γ : Logic) (cover : Γ ⊆ H rank) :
    ∃ b : Assignment, eval Γ b (fiber r r) :=
  ⟨_, eval_root_fiber r Γ cover⟩

/-- Replace each atom by precisely the union of its true fibers in the
finite target cone. -/
def witnessSubst (r : World rank T) (M : Model rank T) (p : ℕ) : Formula :=
  letI := Fintype.ofFinite (Frame r)
  anyOf (Finset.univ.filter fun t : Frame r => M p t.val) (fun t => fiber r t.val)

theorem depth_witnessSubst (r : World rank T) (M : Model rank T) (p : ℕ) :
    (witnessSubst r M p).depth ≤ 3 :=
  depth_anyOf_le fun t _ => fiber_depth_le r t.val

theorem witness_truth (r : World rank T) (M : Model rank T) (V : Model sourceRank S)
    (z : World sourceRank S) (A : Formula) :
    orderSat V z (A.subst (witnessSubst r M)) ↔ orderSat M (encodedMap r V z) A := by
  apply EdgeCluster.map_subst_truth V M (encodedMap r V) (witnessSubst r M)
    (fun {_ _} h => encodedMap_forth r V h) (fun {_ _} h => encodedMap_back r V h) _ A z
  intro p y
  simp only [witnessSubst, ord_any, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, ht, hf⟩
    rwa [(sat_fiber r V y t.val t.property).mp hf]
  · intro ht
    have hr := encodedMap_range r V y
    exact ⟨⟨_, hr⟩, ht, (sat_fiber r V y _ hr).mpr rfl⟩

private theorem counterinstance {A : Formula} (h : A ∉ H rank) :
    ∃ (b : Assignment) (s : ℕ → Formula),
      (∀ p, (s p).depth ≤ 3) ∧ ¬eval (H rank) b (A.subst s) := by
  change ¬∀ (T : Capacity) (M : Model rank T) (r : World rank T), orderSat M r A at h
  push Not at h
  obtain ⟨cap, M, r, bad⟩ := h
  let b : Assignment := fun p => fixture r p r
  let s := witnessSubst r M
  have valid : imp (fiber r r) (A.subst s).neg ∈ H rank := by
    intro c V z hg hs
    have root := (sat_fiber r V z r le_rfl).mp hg
    exact bad (root ▸ (witness_truth r M V z A).mp hs)
  exact ⟨b, s, depth_witnessSubst r M, (valid_eval b valid) (eval_root_fiber r _ (.refl _))⟩

/-- Each rank-bounded hyperedge logic is a fixed point, with no restriction
on the multiplicities or on the cardinality of the target vertex set. -/
theorem H_fixed (rank : ℕ) : metaLogic (H rank) = H rank := by
  ext A
  constructor
  · intro hall
    by_contra hn
    obtain ⟨b, s, _, bad⟩ := counterinstance hn
    exact bad (hall _ (eval_classical _ b) rfl s)
  · intro h v hc hv s
    have eq := classical_determined hc
    rw [hv] at eq
    rw [eq]
    exact valid_eval _ (H_subst h s)

theorem H_attainable (rank : ℕ) (a : Assignment) : IsMcKinsey (eval (H rank) a) :=
  fixed_iff_every_assignment.mp (H_fixed rank) a

theorem ValM_subset_H (rank : ℕ) : ValM ⊆ H rank :=
  external_isGLB_fixed.1 (H_fixed rank)

/-- The same replacement-depth bound works at every prescribed atomic row. -/
theorem depth_of_witnesses (rank : ℕ) (a : Assignment) (C : Formula)
    (h : eval (H rank) a C.dia) :
    ∃ s : ℕ → Formula, (∀ p, (s p).depth ≤ 3) ∧ eval (H rank) a (C.subst s) := by
  change C.neg ∉ H rank at h
  obtain ⟨b, s, hd, bad⟩ := counterinstance h
  obtain ⟨t, ht, hf⟩ := transfer_false_witness
    (boxedTheory_normal (eval_classical _ a) (H_attainable rank a)) a b s hd bad
  exact ⟨t, ht, Classical.byContradiction hf⟩

end
end McKinsey.Hyperedge
