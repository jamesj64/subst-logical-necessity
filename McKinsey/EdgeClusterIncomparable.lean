module

public import McKinsey.EdgeClusterSeparation

/-! Two formulas witness incomparability between the edge-frame logic and
every stage from three through the limit. -/

@[expose] public section
namespace McKinsey
namespace EdgeCluster

/-- At a fixed pair of coordinates the copy bit distinguishes at most two worlds. -/
theorem neg_detector_three_mem_K : (ClusterSize.detector 3).neg ∈ K := by
  apply mem_K_iff_frames.mpr
  intro r V z h
  obtain ⟨_, _, f, hf⟩ := ClusterSize.detector_cluster V z 3 h
  have between (i j : Fin 3) : (f i).val ≤ (f j).val :=
    (hf i).2.1.trans (hf j).1
  apply Fintype.not_injective_of_card_lt (fun i => (f i).val.bit) (by simp)
  intro i j hbit
  obtain ⟨hY, hH⟩ := coords_of_mutual (between i j) (between j i)
  exact f.injective (Subtype.ext (world_ext hY hH hbit))

private theorem incomparable_of_bounds {Γ : Logic} (lower : ClusterSize.omegaStage ⊆ Γ)
    (upper : Γ ⊆ ClusterSize.stage 3) : ¬ K ⊆ Γ ∧ ¬ Γ ⊆ K :=
  ⟨fun h => ClusterSize.neg_detector_not_mem_succ 2 (upper (h neg_detector_three_mem_K)),
   fun h => separatingFormula_not_mem_K (h (lower separatingFormula_mem_omegaStage))⟩

theorem K_incomparable_stage (k : ℕ) (hk : 3 ≤ k) :
    ¬ K ⊆ ClusterSize.stage k ∧ ¬ ClusterSize.stage k ⊆ K := by
  apply incomparable_of_bounds (ClusterSize.omega_strict_stage k (by omega)).1
  intro A hA n q T extra bound
  exact hA n q T extra (fun i hi => (bound i hi).trans_le hk)

theorem K_incomparable_omegaStage :
    ¬ K ⊆ ClusterSize.omegaStage ∧ ¬ ClusterSize.omegaStage ⊆ K :=
  incomparable_of_bounds Set.Subset.rfl (ClusterSize.omega_strict_stage 3 (by decide)).1

end EdgeCluster

/-- The edge-frame logic and the third stage are incomparable attainable boxed theories. -/
theorem fixed_points_not_chain :
    ∃ Γ Δ : Logic, metaLogic Γ = Γ ∧ metaLogic Δ = Δ ∧ ¬ Γ ⊆ Δ ∧ ¬ Δ ⊆ Γ :=
  ⟨EdgeCluster.K, ClusterSize.stage 3, EdgeCluster.K_fixed,
    ClusterSize.hierarchy_fixed_points.1 3 (by decide), EdgeCluster.K_incomparable_stage 3 le_rfl⟩

end McKinsey
