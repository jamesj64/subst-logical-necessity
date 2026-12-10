module

public import McKinsey.Assignment
public import McKinsey.ClusterRoot
public import McKinsey.ClusterFork
public import McKinsey.StageOne

/-! The substitution associated to a countermodel on a finite target cone. -/

@[expose] public section

namespace McKinsey.ClusterSize

open Formula

variable {n q : ℕ} {T : Finset (Fin n)} {extra : Fin n → Fin (q + 1)}

private noncomputable def replacements (r : World n q T extra)
    (V : ℕ → World n q T extra → Prop) (fiber : World n q T extra → Formula)
    (p : ℕ) : Formula := by
  classical
  letI := Fintype.ofFinite (World n q T extra)
  exact anyOf (Finset.univ.filter fun t => r ≤ t ∧ V p t) fiber

private theorem replacement_depth (r : World n q T extra)
    (V : ℕ → World n q T extra → Prop) (fiber : World n q T extra → Formula)
    (hf : ∀ t, (fiber t).depth ≤ 3) (p : ℕ) :
    (replacements r V fiber p).depth ≤ 3 :=
  depth_anyOf_le fun t _ => hf t

private theorem substitution_truth {W : Type*} [Preorder W] (N : ℕ → W → Prop)
    (r : World n q T extra) (V : ℕ → World n q T extra → Prop)
    (f : W → World n q T extra) (fiber : World n q T extra → Formula)
    (range : ∀ z, r ≤ f z) (forth : ∀ ⦃z y⦄, z ≤ y → f z ≤ f y)
    (back : ∀ ⦃z t⦄, f z ≤ t → ∃ y, z ≤ y ∧ f y = t)
    (describes : ∀ z t, r ≤ t → (orderSat N z (fiber t) ↔ f z = t))
    (z : W) (A : Formula) :
    orderSat N z (A.subst (replacements r V fiber)) ↔ orderSat V (f z) A := by
  classical
  induction A generalizing z with
  | atom p =>
    change orderSat N z (replacements r V fiber p) ↔ V p (f z)
    simp only [replacements, ord_any, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ⟨ht, hp⟩, hz⟩
      rwa [(describes z t ht).mp hz]
    · intro hp
      exact ⟨_, ⟨range z, hp⟩, (describes z _ (range z)).mpr rfl⟩
  | bot => rfl
  | imp A B ihA ihB => exact imp_congr (ihA z) (ihB z)
  | box A ih =>
    constructor
    · intro h t ht
      obtain ⟨y, hy, rfl⟩ := back ht
      exact (ih y).mp (h y hy)
    · intro h y hy
      exact (ih y).mpr (h _ (forth hy))

/-- The target may come from any bounded stage or from the unbounded class.
At the limit choose a finite number of marker cells for this target alone. -/
theorem bound_false_instance (bound : Option ℕ) (hk : ∀ k, bound = some k → 2 ≤ k)
    (a : Assignment) {A : Formula} (hn : A ∉ boundLogic bound) :
    ∃ s : ℕ → Formula, (∀ p, (s p).depth ≤ 3) ∧ ¬ eval (boundLogic bound) a (A.subst s) := by
  classical
  rw [mem_boundLogic] at hn
  push Not at hn
  obtain ⟨n, q, T, extra, ok, V, r, hr⟩ := hn
  let m := bound.getD (max 2 (q+1))
  have hm : 2 ≤ m := by cases bound <;> simp_all [m]
  have fits : ∀ k, bound = some k → m ≤ k := by
    intro k he
    simp [m, he]
  have cap : ∀ i ∈ r.active, (extra i).val < m := by
    intro i hi
    cases bound with
    | none => exact (extra i).isLt.trans_le (Nat.le_max_right ..)
    | some k => exact ok i (r.allowed hi)
  let fiber := clusterFiber m r
  let s := replacements r V fiber
  have implication : Formula.imp (fiber r) (A.subst s).neg ∈ boundLogic bound := by
    apply mem_boundLogic.mpr
    intro ns qs Ts es _ N z hroot hs
    have hmap := (sat_clusterFiber hm r N z r le_rfl).mp hroot
    apply hr
    rw [← hmap]
    exact (substitution_truth N r V (clusterMap m r N) fiber (clusterMap_range m r N)
      (fun {_ _} h => clusterMap_forth m r N h) (fun {_ _} h => clusterMap_back hm r cap N h) (sat_clusterFiber hm r N) z A).mp hs
  let b := clusterRootAssignment r
  have rootTrue : eval (boundLogic bound) b (fiber r) :=
    eval_clusterRootFiber hm r cap (boundLogic bound)
      (fun _ hi => eval_clusterP bound b m r hi)
      (fun _ hi => eval_clusterQ b (by omega) fits r (r.active_le hi))
  apply transfer_false_witness (boundLogic_normal bound) a b s
  · exact replacement_depth r V fiber (depth_clusterFiber m r)
  · exact (boundLogic_valid_eval bound b implication) rootTrue

theorem bound_canonical_mckinsey (bound : Option ℕ) (hk : ∀ k, bound = some k → 2 ≤ k)
    (a : Assignment) : IsMcKinsey (eval (boundLogic bound) a) := by
  intro A
  constructor
  · intro h s
    exact boundLogic_valid_eval bound a ((boundLogic_normal bound).sub s h)
  · intro hall
    by_contra hf
    obtain ⟨s, _, hs⟩ := bound_false_instance bound hk a hf
    exact hs (hall s)

theorem bound_depth_three (bound : Option ℕ) (hk : ∀ k, bound = some k → 2 ≤ k)
    (a : Assignment) (A : Formula) (h : eval (boundLogic bound) a A.dia) :
    ∃ s : ℕ → Formula, (∀ p, (s p).depth ≤ 3) ∧ eval (boundLogic bound) a (A.subst s) := by
  change A.neg ∉ boundLogic bound at h
  obtain ⟨s, hd, hs⟩ := bound_false_instance bound hk a h
  exact ⟨s, hd, Classical.byContradiction hs⟩

theorem stage_canonical_mckinsey (k : ℕ) (hk : 0 < k) (a : Assignment) :
    IsMcKinsey (eval (stage k) a) := by
  by_cases h : k = 1
  · rw [h, stage_one_eq_Med]
    exact canonical_mckinsey false a
  · apply bound_canonical_mckinsey (some k)
    intro j he
    cases he
    omega

theorem omega_canonical_mckinsey (a : Assignment) : IsMcKinsey (eval omegaStage a) :=
  bound_canonical_mckinsey none (by simp) a

theorem hierarchy_fixed_points :
    (∀ k, 0 < k → metaLogic (stage k) = stage k) ∧ metaLogic omegaStage = omegaStage :=
  ⟨fun k hk => fixed_iff_every_assignment.mpr (stage_canonical_mckinsey k hk),
    fixed_iff_every_assignment.mpr omega_canonical_mckinsey⟩

/-- Each finite stage gives a different extension on the same assignment. -/
theorem infinitely_many_extensions (a : Assignment) :
    ∃ f : ℕ → (Formula → Prop), Function.Injective f ∧ ∀ i, Extends (f i) a := by
  have desc : StrictAnti (fun i : ℕ => stage (i+1)) :=
    strictAnti_nat_of_succ_lt fun i => strict_stages (i+1) (Nat.zero_lt_succ _)
  refine ⟨fun i => eval (stage (i+1)) a, ?_, fun i =>
    ⟨eval_classical .., stage_canonical_mckinsey _ (Nat.zero_lt_succ _) a, rfl⟩⟩
  intro i j h
  exact desc.injective (congrArg boxedTheory h)

theorem external_bounds :
    S4MPlus ⊆ ValM ∧ ValM ⊆ omegaStage ∧ S4MPlus ⊂ omegaStage := by
  have hu : ValM ⊆ omegaStage := external_isGLB_fixed.1 hierarchy_fixed_points.2
  exact ⟨S4MPlus_subset_ValM, hu, S4MPlus_subset_ValM.trans hu, omegaStage_not_subset_S4MPlus⟩

theorem external_strict_stage (k : ℕ) (hk : 0 < k) : ValM ⊂ stage k :=
  lt_of_le_of_lt external_bounds.2.1 (omega_strict_stage k hk)

end McKinsey.ClusterSize
