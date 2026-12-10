module

public import McKinsey.HyperedgeInclusions
public import McKinsey.HyperedgeSeparator
public import McKinsey.HyperedgeLimit
public import McKinsey.ExternalFork

/-! The previous two upper bounds for external validity have an intersection
which strictly contains an attainable rank-two upper bound.  No fixed-point
assumption on external validity enters the proof. -/
@[expose] public section
namespace McKinsey.Hyperedge

/-- The explicit negative guarded ternary recurrence is valid on all
two-copy graphs and all singleton clusters, but not on all rank-two hypergraphs. -/
theorem H_two_ssubset_inter : H 2 ⊂ EdgeCluster.K ∩ ClusterSize.omegaStage :=
  ⟨H_two_subset_inter, fun reverse =>
    separator_not_mem_H_two (reverse ⟨separator_mem_K, separator_mem_omegaStage⟩)⟩

/-- The unconditional strengthened upper bound. -/
theorem external_strict_upper_bound :
    ValM ⊆ H 2 ∧ H 2 ⊂ EdgeCluster.K ∩ ClusterSize.omegaStage :=
  ⟨ValM_subset_H 2, H_two_ssubset_inter⟩

/-- In particular, the intersection of the older upper bounds contains a
formula outside external validity, independently of whether ValM is attainable. -/
theorem ValM_ssubset_inter : ValM ⊂ EdgeCluster.K ∩ ClusterSize.omegaStage :=
  ⟨(ValM_subset_H 2).trans H_two_subset_inter, fun reverse =>
    separator_not_mem_H_two (ValM_subset_H 2 (reverse ⟨separator_mem_K, separator_mem_omegaStage⟩))⟩

/-- The complete external-bound chain displayed in the manuscript. -/
theorem external_bounds_chain :
    S4MPlus ⊂ ValM ∧ ValM ⊆ unboundedH ∧ unboundedH ⊂ H 2 ∧
    H 2 ⊂ EdgeCluster.K ∩ ClusterSize.omegaStage ∧
    EdgeCluster.K ∩ ClusterSize.omegaStage ⊂ ClusterSize.omegaStage ∧
    ClusterSize.omegaStage ⊂ L ∧ L ⊂ Med := by
  refine ⟨S4MPlus_ssubset_ValM, ValM_subset_unboundedH, unboundedH_ssubset 2,
    H_two_ssubset_inter, ⟨fun _ h => h.2, ?_⟩, ?_, ?_⟩
  · intro h
    apply EdgeCluster.K_incomparable_omegaStage.2
    exact fun _ hmem => (h hmem).1
  · rw [← ClusterSize.stage_two_eq_L]
    exact ClusterSize.omega_strict_stage 2 (by decide)
  · rw [← ClusterSize.stage_two_eq_L, ← ClusterSize.stage_one_eq_Med]
    exact ClusterSize.strict_stages 1 (by decide)

end McKinsey.Hyperedge
