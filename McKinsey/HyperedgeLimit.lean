module

public import McKinsey.HyperedgeWitness
public import McKinsey.HyperedgeArityChain
public import McKinsey.FiniteIntersections

/-! Every individual target is finite, but its definable fibers work for all
source ranks at once. This proves the reverse fixed-point inclusion at the
unrestricted rank limit; directedness alone gives only the forward inclusion. -/

@[expose] public section
namespace McKinsey.Hyperedge
open Formula
noncomputable section
open Classical

private theorem unbounded_forward : unboundedH ⊆ metaLogic unboundedH := by
  rw [unboundedH_eq_inter]
  apply FixedIntersection.directed_inter_subset_meta (fun r : ℕ => H (r+1))
    (fun r => H_fixed (r+1))
  intro i j
  exact ⟨max i j, H_antitone (Nat.succ_le_succ (le_max_left _ _)),
    H_antitone (Nat.succ_le_succ (le_max_right _ _))⟩

private theorem unbounded_counterinstance {A : Formula} (h : A ∉ unboundedH) :
    ∃ (b : Assignment) (s : ℕ → Formula),
      (∀ p, (s p).depth ≤ 3) ∧ ¬eval unboundedH b (A.subst s) := by
  change ¬∀ (k : ℕ) (cap : Capacity) (M : Model k cap) (r : World k cap), orderSat M r A at h
  push Not at h
  obtain ⟨k, cap, M, r, bad⟩ := h
  obtain ⟨b, hi⟩ := designated_fiber r unboundedH (fun _ hv => hv k)
  let s := witnessSubst r M
  have valid : imp (fiber r r) (A.subst s).neg ∈ unboundedH := by
    intro n c V z hg hs
    have root := (sat_fiber r V z r le_rfl).mp hg
    exact bad (root ▸ (witness_truth r M V z A).mp hs)
  have hr := unbounded_forward valid (eval unboundedH b) (eval_classical ..) rfl atom
  rw [subst_id] at hr
  exact ⟨b, s, depth_witnessSubst r M, hr hi⟩

theorem unboundedH_fixed : metaLogic unboundedH = unboundedH := by
  apply Set.Subset.antisymm _ unbounded_forward
  intro A hall
  by_contra hn
  obtain ⟨b, s, _, bad⟩ := unbounded_counterinstance hn
  exact bad (hall _ (eval_classical _ b) rfl s)

theorem unboundedH_attainable (a : Assignment) : IsMcKinsey (eval unboundedH a) :=
  fixed_iff_every_assignment.mp unboundedH_fixed a

theorem ValM_subset_unboundedH : ValM ⊆ unboundedH :=
  external_isGLB_fixed.1 unboundedH_fixed

theorem unboundedH_depth_of_witnesses (a : Assignment) (C : Formula)
    (h : eval unboundedH a C.dia) :
    ∃ s : ℕ → Formula, (∀ p, (s p).depth ≤ 3) ∧ eval unboundedH a (C.subst s) := by
  change C.neg ∉ unboundedH at h
  obtain ⟨b, s, hd, bad⟩ := unbounded_counterinstance h
  obtain ⟨t, ht, hf⟩ := transfer_false_witness
    (boxedTheory_normal (eval_classical _ a) (unboundedH_attainable a)) a b s hd bad
  exact ⟨t, ht, Classical.byContradiction hf⟩

end
end McKinsey.Hyperedge
