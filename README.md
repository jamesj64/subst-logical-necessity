# Substitution Underdetermines Logical Necessity

[Paper (PDF)](output/pdf/mckinsey-paper-revised.pdf) · [LaTeX source](mckinsey-paper-revised.tex)

For every atomic assignment, the paper constructs infinitely many McKinsey valuations. Their boxed theories form a strictly descending chain beginning at Medvedev's modal logic $\mathrm{Med} = L_1 \supsetneq L_2 \supsetneq L_3 \supsetneq \cdots$, and the intersection $L_\omega = \bigcap_{k \geq 1} L_k$ is itself attainable, yielding infinitely many fixed points of Bevan's meta-logic operator. Every stage below $\mathrm{Med}$ omits the Grzegorczyk axiom $G(p)$ and has true possibilities requiring a substitution of modal depth three, refuting Bacon and Fine's uniqueness and witness-depth conjectures and settling Friedman's modal Problem 42 affirmatively. A single depth-three substitution tests the necessity of $G(p)$ simultaneously across all McKinsey extensions of a given assignment. Every logic in the chain is a modal companion of Medvedev's intuitionistic logic $\mathrm{ML}$, and external validity satisfies $\mathrm{S4M}^+ \subsetneq \mathrm{Val}_{\mathrm{M}} \subsetneq L_\omega \subsetneq \mathrm{Med}$.

## Build and check

The project uses Lean 4.36.0 and mathlib v4.36.0, pinned in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). From the project root run

```sh
lake --wfail build
lake env lean Audit.lean
```

The [audit](Audit.lean) checks that the project root imports every proof module and examines every declaration, including private and generated declarations. It rejects project axioms and dependencies beyond `propext`, `Classical.choice`, and `Quot.sound`. It checked 1,765 declarations, including 1,243 theorems, across 49 project modules.

## Paper-to-Lean index

Names below are relative to `McKinsey`. General cluster results are in `McKinsey.ClusterSize`.

| Paper | Lean declarations | Proof |
| --- | --- | --- |
| Theorem 1. Two extensions distinguished by Grzegorczyk | `main_theorem`, `nonuniqueness`, `friedman_problem_42` | [Results](McKinsey/Results.lean) |
| Lemma 2. Canonical truth of every frame-valid formula | `valid_eval`, `ClusterSize.boundLogic_valid_eval` | [Two-copy proof](McKinsey/Amalgamation.lean) · [general proof](McKinsey/ClusterAmalgamation.lean) |
| Lemma 3. Guarded depth-two detector | `cycle_detect`, `marked_cycle`, `depth_cycleTest` | [Cycle detector](McKinsey/CycleDetector.lean) |
| Lemma 4. Bounded morphism and exact fibers | `encodedMap_forth`, `encodedMap_back`, `encodedMap_cone_image`, `sat_fiber` | [Encoding](McKinsey/Encoding.lean) |
| Corollary 5. Depth-three witnesses at the two-copy stage | `depth_of_witnesses`, `false_instance_fresh` | [Witness](McKinsey/Witness.lean) · [fresh-letter version](McKinsey/FreshWitness.lean) |
| Theorem 6. All finite stages and the limit | `ClusterSize.stage_canonical_mckinsey`, `omega_canonical_mckinsey`, `bound_depth_three`, `strict_stages`, `omega_eq_intersection`, `omega_strict_stage` in the same namespace | [Countermodel-to-substitution proof](McKinsey/ClusterWitness.lean) · [separation and stage two](McKinsey/ClusterSize.lean) · [stage one](McKinsey/StageOne.lean) |
| Theorem 7. Optimal witness depth and refutation of Conjecture 4.5.15 | `depth_two_mckinsey_iff_med`, `no_depth_two_witness_of_omits_grz`, `med_depth_two_witnesses`, `UniformWitness.explicit_depth_three_all_stages` | [Lower bound](McKinsey/OptimalDepth.lean) · [Medvedev upper bound](McKinsey/Witness.lean) · [explicit optimal witness](McKinsey/UniformWitness.lean) |
| Proposition 8. Universal single-substitution tests for Grzegorczyk | `UniformWitness.single_instance`, `UniformWitness.universal_depth_three_instance` | [Uniform witnesses](McKinsey/UniformWitness.lean) |
| Proposition 10. Assignment independence and fixed-point characterization | `assignment_independence`, `attainable_iff_fixed`, `least_fixed_iff_external_fixed` | [Assignment](McKinsey/Assignment.lean) |
| Corollary 11. Infinitely many extensions and fixed points | `ClusterSize.infinitely_many_extensions`, `ClusterSize.hierarchy_fixed_points` | [Cluster witness](McKinsey/ClusterWitness.lean) |
| Proposition 12. Gödel–Tarski fragment equals intuitionistic ML (and boxed-atom agreement) | `ClusterSize.translate_mem_stage_iff`, `ClusterSize.translate_mem_omega_iff`, `ClusterSize.boxed_atoms_mem_omega_iff` | [Translation and tokens](McKinsey/Companion.lean) · [all multiplicities](McKinsey/StageOne.lean) |
| After Corollary 14. For each atomic assignment, $L_2$ is the greatest attainable boxed theory omitting $G(p)$ | `NonGrzBound.boxed_subset_two_copy_iff`, `NonGrzBound.greatest_nonGrz_attainable` | [Two-copy upper bound](McKinsey/NonGrzBound.lean) |
| Proposition 15 and Corollary 17. Strict separation $\mathrm{S4M}^+ \subsetneq \mathrm{Val}_{\mathrm{M}}$ and external validity bounds | `delta2_branching_neg_mem_ValM`, `SplitFork.delta2_branching_neg_not_mem_S4MPlus`, `delta2_branching_separates`, `S4MPlus_ssubset_ValM`, `ClusterSize.external_bounds`, `ClusterSize.external_strict_stage` | [External fork](McKinsey/ExternalFork.lean) · [four-world counterframe](McKinsey/StrictLower.lean) · [external bounds](McKinsey/ClusterWitness.lean) |
| Proposition 16 and Corollary 17. An attainable edge logic strictly separates external validity from the cluster limit and is incomparable with every stage from three onward | `EdgeCluster.K_attainable`, `ValM_ssubset_omegaStage`, `EdgeCluster.K_incomparable_stage`, `EdgeCluster.K_incomparable_omegaStage`, `fixed_points_not_chain` | [Attainability](McKinsey/EdgeClusterWitness.lean) · [strict upper bound](McKinsey/EdgeClusterSeparation.lean) · [incomparability](McKinsey/EdgeClusterIncomparable.lean) |
| Proposition 18. Direct failure of rule (R1) across $L_2, L_3, \dots, L_\omega$ | `r1_grz_premise_omega`, `r1_grz_premise_stage`, `not_R1Closed`, `not_R1Closed_stage`, `not_R1Closed_omegaStage` | [Rule R1](McKinsey/R1.lean) |

Corollaries 13 and 14 have manuscript proofs. The decision result uses the computable Gödel–Tarski translation and the $\Pi^0_1$-completeness of $\mathrm{ML}$ proved in [Pawłowski's 2026 preprint](https://arxiv.org/abs/2609.11576) (and independent undecidability in [Almeida and Knudstorp 2026](https://arxiv.org/abs/2609.13359)). The Grzegorczyk extension result uses the Blok–Esakia theorem. Those literature results and the corresponding metatheoretic deductions are outside this Lean development.

## Semantics and proof details

- [Core](McKinsey/Core.lean) defines formulas, simultaneous substitution, classical valuations and the McKinsey biconditional. [Presentation](McKinsey/Presentation.lean) relates the original coordinate representation to explicit finite frames.
- The [general coordinate map](McKinsey/ClusterMap.lean) assigns target vertices by endpoint color. The [marking lemmas](McKinsey/ClusterMark.lean), [selectors](McKinsey/ClusterSelectors.lean) and [fiber formulas](McKinsey/ClusterEncoding.lean) recover active vertices and distinguish copies. The [root calculation](McKinsey/ClusterRoot.lean) supplies the positive tests needed for the falsifying substitution. The image of each source cone is the target cone at its image point.
- The finite-stage and limit proofs cover mixed multiplicities directly. When encoding a target, the construction chooses enough labels for its largest active cluster. Surplus labels at a smaller target coordinate map to copy zero. Bevan's literal substitution transfers the resulting witness to the prescribed atomic assignment without increasing its depth.
- [Upper](McKinsey/Upper.lean) and [Lower](McKinsey/Lower.lean) prove the Bacon–Fine bounds used in the paper. [Subset](McKinsey/Subset.lean) treats their recursive subset principle, [FiniteOrder](McKinsey/FiniteOrder.lean) proves validity of Grzegorczyk on finite partial orders, [ExternalFork](McKinsey/ExternalFork.lean) and [StrictLower](McKinsey/StrictLower.lean) prove $\mathrm{S4M}^+ \subsetneq \mathrm{Val}_{\mathrm{M}}$ via $\neg\delta_2(C, q)$, and [R1](McKinsey/R1.lean) proves failure of rule (R1) across all non-Medvedev stages $L_2, L_3, \dots, L_\omega$.

## Disclosure of AI assistance

The mathematical proofs, counterexamples, and Lean 4 formalization in this repository were developed with the assistance of GPT-6.2 Astra. All main results in the table above are independently machine-checked by Lean 4 without custom axioms.
