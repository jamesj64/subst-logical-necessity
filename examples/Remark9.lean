import McKinsey

/-! The exact depth threshold for implicit definability in Remark 9.
Run from the project root: `lake env lean examples/Remark9.lean`. -/

namespace McKinsey.Remark9
open Formula ClusterSize

/-- Two McKinsey valuations extending the same atomic assignment cannot differ at depth ≤ 2. -/
theorem agree_below_three {v w : Formula → Prop}
    (vc : IsClassical v) (vm : IsMcKinsey v) (wc : IsClassical w) (wm : IsMcKinsey w)
    (same : atoms v = atoms w) {A : Formula} (hd : A.depth ≤ 2) : v A ↔ w A := by
  have left := depth_two_mckinsey_iff_med vc vm A hd
  rw [same] at left
  exact left.trans (depth_two_mckinsey_iff_med wc wm A hd).symm

/-- A specific depth-three formula distinguishes every adjacent pair of positive stages.
The formula is independent of the atomic assignment. -/
theorem adjacent_separator (k : ℕ) (hk : 0 < k) :
    (detector (k+1)).neg.box.depth = 3 ∧
    ∀ a, eval (stage k) a (detector (k+1)).neg.box ∧
      ¬eval (stage (k+1)) a (detector (k+1)).neg.box := by
  let A := (detector (k+1)).neg.box
  have split (a : Assignment) : eval (stage k) a A ∧ ¬eval (stage (k+1)) a A :=
    ⟨neg_detector_mem_stage k hk, neg_detector_not_mem_succ k⟩
  refine ⟨?_, split⟩
  have upper : A.depth ≤ 3 := by
    simp only [A, depth, neg, Nat.max_zero]
    have := detector_depth (k+1)
    omega
  have lower : ¬ A.depth ≤ 2 := by
    intro h
    let a : Assignment := fun _ => False
    have agree := agree_below_three (eval_classical (stage k) a) (stage_canonical_mckinsey k hk a)
      (eval_classical (stage (k+1)) a) (stage_canonical_mckinsey (k+1) (by omega) a) rfl h
    exact (split a).2 (agree.mp (split a).1)
  change A.depth = 3
  omega

/-- In the explicit Grzegorczyk contrast, it is the *replacement* that has depth
three. The tested instance has depth six. The same replacement works at every
non-Medvedev stage of the chain, including the limit. -/
theorem grz_instance_depth (a : Assignment) :
    ∃ H : Formula, H.depth = 3 ∧ H.grz.depth = 6 ∧ eval Med a H.grz ∧
      (∀ k, 2 ≤ k → ¬eval (stage k) a H.grz) ∧ ¬eval omegaStage a H.grz := by
  obtain ⟨r, _, hd, hf, hω, hm⟩ := UniformWitness.explicit_depth_three_all_stages a
  refine ⟨UniformWitness.cycleSeparator (atom 1) r, hd, ?_, hm, hf, hω⟩
  simp [grz, theta, depth, hd]

end McKinsey.Remark9

namespace McKinsey.StageReadout
open Formula ClusterSize

private theorem stage_inclusion {i j : ℕ} (h : i ≤ j) : stage j ⊆ stage i := by
  intro B hb n q T extra bound
  exact hb n q T extra (fun x hx => Nat.lt_of_lt_of_le (bound x hx) h)

/-- A single assignment-independent depth-three test reads a cut in the
finite chain: it holds precisely at stages numbered at most k. -/
theorem cut (k : ℕ) (hk : 0 < k) :
    let A := (detector (k+1)).neg.box
    A.depth = 3 ∧ (∀ j, 0 < j → ∀ a, eval (stage j) a A ↔ j ≤ k) ∧
      ∀ a, ¬eval omegaStage a A := by
  refine ⟨(Remark9.adjacent_separator k hk).1, ?_, ?_⟩
  · intro j _ a
    constructor
    · intro hx
      by_contra! h
      exact neg_detector_not_mem_succ k (stage_inclusion (by omega : k + 1 ≤ j) hx)
    · intro h
      exact stage_inclusion h (neg_detector_mem_stage k hk)
  · intro a he
    exact neg_detector_not_mem_succ k ((omega_strict_stage (k+1) (by omega)).1 he)

/-- One finite stage is identified, independent of the assignment, by two
neighboring cuts (one cut suffices to pick out stage one). -/
theorem identify_stage (j k : ℕ) (hj : 0 < j) (hk : 0 < k) (a : Assignment) :
    (eval (stage j) a (detector (k+1)).neg.box ∧
     (1 < k → ¬eval (stage j) a (detector ((k-1)+1)).neg.box)) ↔ j = k := by
  rw [(cut k hk).2.1 j hj a]
  constructor
  · rintro ⟨hle, prev⟩
    by_contra ne
    have hk' : 1 < k := by omega
    exact prev hk' (((cut (k-1) (by omega)).2.1 j hj a).2 (by omega))
  · rintro rfl
    refine ⟨le_rfl, ?_⟩
    intro hg hp
    have := ((cut (j-1) (by omega)).2.1 j hj a).1 hp
    omega

/-- For every box, either all positive stages and their limit satisfy it,
none do, or its truth agrees exactly with one nontrivial depth-three cut. -/
theorem classify_box (A : Formula) :
    ((∀ j, 0 < j → A ∈ stage j) ∧ A ∈ omegaStage) ∨
    ((∀ j, 0 < j → A ∉ stage j) ∧ A ∉ omegaStage) ∨
    ∃ k : ℕ, 0 < k ∧ (∀ j, 0 < j → (A ∈ stage j ↔ j ≤ k)) ∧ A ∉ omegaStage := by
  classical
  by_cases hω : A ∈ omegaStage
  · exact Or.inl ⟨fun j hj => (omega_strict_stage j hj).1 hω, hω⟩
  right
  by_cases h₁ : A ∈ stage 1
  · right
    have ex : ∃ n : ℕ, A ∉ stage (n+1) := by
      by_contra! h
      apply hω
      rw [omega_eq_intersection, Set.mem_iInter]
      exact h
    let k := Nat.find ex
    have fail : A ∉ stage (k+1) := Nat.find_spec ex
    have hk : 0 < k := by
      by_contra! h
      have : k = 0 := by omega
      simp [this, h₁] at fail
    refine ⟨k, hk, ?_, hω⟩
    intro j hj
    constructor
    · intro mem
      by_contra! ng
      exact fail (stage_inclusion (by omega : k+1 ≤ j) mem)
    · intro early
      by_contra non
      have hj' : j-1+1 = j := by omega
      have hh : A ∉ stage (j-1+1) := by simpa only [hj'] using non
      have bad := Nat.find_min' ex hh
      change k ≤ j-1 at bad
      omega
  · exact Or.inl ⟨fun j hj h => h₁ (stage_inclusion (by omega : 1 ≤ j) h), hω⟩

end McKinsey.StageReadout

namespace McKinsey.StageReadout
open Formula ClusterSize

/-- For each formula, one threshold works simultaneously for every assignment.
The limit membership of each boxed subformula stabilizes on the decreasing chain. -/
theorem eventually_agree_limit (A : Formula) :
    ∃ N : ℕ, 0 < N ∧ ∀ j ≥ N, ∀ a : Assignment,
      eval (stage j) a A ↔ eval omegaStage a A := by
  classical
  induction A with
  | atom _ => exact ⟨1, by omega, fun _ _ _ => Iff.rfl⟩
  | bot => exact ⟨1, by omega, fun _ _ _ => Iff.rfl⟩
  | imp A B hA hB =>
    obtain ⟨u, hu, h₁⟩ := hA
    obtain ⟨v, _, h₂⟩ := hB
    refine ⟨max u v, lt_of_lt_of_le hu (Nat.le_max_left ..), fun j hj a => ?_⟩
    exact imp_congr (h₁ j ((Nat.le_max_left ..).trans hj) a)
      (h₂ j ((Nat.le_max_right ..).trans hj) a)
  | box A _ =>
    change ∃ N : ℕ, 0 < N ∧ ∀ j ≥ N, ∀ _ : Assignment, A ∈ stage j ↔ A ∈ omegaStage
    by_cases h : A ∈ omegaStage
    · exact ⟨1, by omega, fun j hj _ =>
        ⟨fun _ => h, fun h' => (omega_strict_stage j (by omega)).1 h'⟩⟩
    · have e : ∃ k : ℕ, A ∉ stage (k+1) := by
        by_contra! hh
        apply h
        rw [omega_eq_intersection, Set.mem_iInter]
        exact hh
      obtain ⟨k, hk⟩ := e
      exact ⟨k+1, by omega, fun j hj _ =>
        ⟨fun h' => False.elim (hk (stage_inclusion hj h')), fun h' => False.elim (h h')⟩⟩

/-- Unlike a finite stage, the limit is not isolated by any finite panel of
formulas of any modal depth. The agreement threshold is independent of the assignment. -/
theorem finite_panel_agrees_limit (F : Finset Formula) :
    ∃ N : ℕ, 0 < N ∧ ∀ j ≥ N, ∀ a : Assignment, ∀ A ∈ F,
      (eval (stage j) a A ↔ eval omegaStage a A) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, by omega, by simp⟩
  | @insert A F _ ih =>
    obtain ⟨u, hu, hA⟩ := eventually_agree_limit A
    obtain ⟨v, _, hF⟩ := ih
    refine ⟨max u v, lt_of_lt_of_le hu (Nat.le_max_left ..), fun j hj a B hB => ?_⟩
    rcases Finset.mem_insert.mp hB with rfl | hB
    · exact hA j ((Nat.le_max_left ..).trans hj) a
    · exact hF j ((Nat.le_max_right ..).trans hj) a B hB

end McKinsey.StageReadout

/-! ## An optimal normal form on the canonical chain

Agreement here concerns all positive finite stages and their limit, not arbitrary
McKinsey extensions. The uniform replacement preserves the entire atomic assignment
dependence of the original formula. The proof is existential, not a translation algorithm. -/

namespace McKinsey.ChainPatterns
open Formula ClusterSize StageReadout

/-- On the canonical chain, any finite set of positive stages has a depth-at-most-three,
assignment-independent characteristic formula. It is false at the limit. -/
theorem finite_selector (s : Finset ℕ) :
    ∃ B : Formula, B.depth ≤ 3 ∧
      (∀ j, 0 < j → ∀ a, eval (stage j) a B ↔ j ∈ s) ∧
      ∀ a, ¬ eval omegaStage a B := by
  classical
  have single (k : ℕ) : ∃ B : Formula, B.depth ≤ 3 ∧
      (∀ j, 0 < j → ∀ a, eval (stage j) a B ↔ j = k) ∧
      ∀ a, ¬ eval omegaStage a B := by
    rcases k with _ | k
    · exact ⟨.bot, by decide, fun j hj _ => by simp [eval, Nat.ne_of_gt hj], fun _ => id⟩
    rcases k with _ | k
    · refine ⟨_, le_of_eq (cut 1 (by omega)).1, ?_, (cut 1 (by omega)).2.2⟩
      intro j hj a
      rw [(cut 1 (by omega)).2.1 j hj a]; omega
    · let C := (detector (k+2+1)).neg.box
      let D := (detector (k+1+1)).neg.box
      refine ⟨C.conj D.neg, ?_, ?_, ?_⟩
      · have hc : C.depth = 3 := (cut (k+2) (by omega)).1
        have hd : D.depth = 3 := (cut (k+1) (by omega)).1
        simp [conj, neg, depth, hc, hd]
      · intro j hj a
        have hc : eval (stage j) a C ↔ j ≤ k+2 := (cut (k+2) (by omega)).2.1 j hj a
        have hd : eval (stage j) a D ↔ j ≤ k+1 := (cut (k+1) (by omega)).2.1 j hj a
        change (¬(eval _ a C → ¬¬eval _ a D)) ↔ _
        rw [hc, hd]; push Not; omega
      · intro a
        have hc : ¬eval omegaStage a C := (cut (k+2) (by omega)).2.2 a
        change ¬ ¬ (eval omegaStage a C → _)
        tauto
  induction s using Finset.induction_on with
  | empty => exact ⟨.bot, by decide, fun _ _ _ => by simp [eval], fun _ => id⟩
  | @insert k s _ ih =>
    obtain ⟨B,hB,fB,lB⟩ := single k
    obtain ⟨D,hD,fD,lD⟩ := ih
    refine ⟨B.disj D, ?_, ?_, ?_⟩
    · simp [disj, neg, depth, hB, hD]
    · intro j hj a
      change (¬eval (stage j) a B → eval (stage j) a D) ↔ _
      rw [fB j hj a,fD j hj a,Finset.mem_insert]; tauto
    · intro a
      change ¬(¬eval omegaStage a B → eval omegaStage a D)
      exact fun h => lD a (h (lB a))

/-- For fixed atomic data, unrestricted modal depth defines no further patterns
along this particular chain. The replacement ignores the new assignment. -/
theorem depth_three_normal_form (A : Formula) (a : Assignment) :
    ∃ B : Formula, B.depth ≤ 3 ∧
      (∀ j, 0 < j → ∀ b, eval (stage j) b B ↔ eval (stage j) a A) ∧
      ∀ b, eval omegaStage b B ↔ eval omegaStage a A := by
  classical
  obtain ⟨N, _, hN⟩ := eventually_agree_limit A
  by_cases lim : eval omegaStage a A
  · let s := (Finset.range N).filter (fun j => ¬eval (stage j) a A)
    obtain ⟨C, hC, h, lh⟩ := finite_selector s
    refine ⟨C.neg, by simp [neg, depth, hC], ?_, ?_⟩
    · intro j hj b
      change (¬eval (stage j) b C) ↔ _
      rw [h j hj b]
      by_cases e : j < N
      · simp [s, e]
      · have late := (hN j (by omega) a).mpr lim
        simp [s, e, late]
    · intro b
      exact ⟨fun _ => lim, fun _ => lh b⟩
  · let s := (Finset.range N).filter (fun j => eval (stage j) a A)
    obtain ⟨C, hC, h, lh⟩ := finite_selector s
    refine ⟨C, hC, ?_, ?_⟩
    · intro j hj b
      rw [h j hj b]
      by_cases e : j < N
      · simp [s, e]
      · have late : ¬eval (stage j) a A := fun hh => lim ((hN j (by omega) a).mp hh)
        simp [s, e, late]
    · intro b
      tauto
/-- The same replacement works for *all* atomic assignments. Keep the outer Boolean
skeleton and atoms; boxed subformulas have assignment-independent truth. -/
theorem uniform_depth_three (A : Formula) :
    ∃ B : Formula, B.depth ≤ 3 ∧
      (∀ j, 0 < j → ∀ a, eval (stage j) a B ↔ eval (stage j) a A) ∧
      ∀ a, eval omegaStage a B ↔ eval omegaStage a A := by
  induction A with
  | atom p => exact ⟨.atom p, by simp [depth], fun _ _ _ => Iff.rfl, fun _ => Iff.rfl⟩
  | bot => exact ⟨.bot, by decide, fun _ _ _ => Iff.rfl, fun _ => Iff.rfl⟩
  | imp A D ihA ihD =>
    obtain ⟨B,hB,fB,lB⟩ := ihA
    obtain ⟨C,hC,fC,lC⟩ := ihD
    exact ⟨B.imp C, by simp [depth, hB, hC],
      fun j hj a => imp_congr (fB j hj a) (fC j hj a),
      fun a => imp_congr (lB a) (lC a)⟩
  | box A _ =>
    obtain ⟨B,hB,fB,lB⟩ := depth_three_normal_form A.box (fun _ => False)
    exact ⟨B,hB,fB,lB⟩

/-- Depth two does not suffice, even if the assignment is fixed and only stages
one and two are observed. -/
theorem two_not_enough (a : Assignment) :
    ∃ A : Formula, ∀ B : Formula, B.depth ≤ 2 →
      ¬ ((eval (stage 1) a B ↔ eval (stage 1) a A) ∧
         (eval (stage 2) a B ↔ eval (stage 2) a A)) := by
  refine ⟨(detector 2).neg.box, ?_⟩
  intro B hB h
  have split := (Remark9.adjacent_separator 1 (by omega)).2 a
  have agree := Remark9.agree_below_three (eval_classical (stage 1) a)
    (stage_canonical_mckinsey 1 (by omega) a) (eval_classical (stage 2) a)
    (stage_canonical_mckinsey 2 (by omega) a) rfl hB
  exact split.2 (h.2.mp (agree.mp (h.1.mpr split.1)))

end McKinsey.ChainPatterns

/-! Semantics of the coded box classifier for the canonical chain. Index zero
in `initial` denotes the empty profile; positive k denotes the first k stages.
This is not a machine-checked proof of the recursion-theoretic upper bound. -/

namespace McKinsey.StageReadout
open ClusterSize Companion.IntFormula

inductive CutProfile where
  | all
  | initial (k : ℕ)
  deriving DecidableEq

/-- Truth on every positive stage and at the limit. -/
def CutProfile.Describes (A : Formula) : CutProfile → Prop
  | .all => (∀ j, 0 < j → A ∈ stage j) ∧ A ∈ omegaStage
  | .initial k => (∀ j, 0 < j → (A ∈ stage j ↔ j ≤ k)) ∧ A ∉ omegaStage

/-- The three alternatives of `classify_box` yield a *unique* output code. -/
theorem unique_cut_profile (A : Formula) : ∃! c, CutProfile.Describes A c := by
  have unique {u v : CutProfile} (hu : CutProfile.Describes A u)
      (hv : CutProfile.Describes A v) : u = v := by
    cases u with
    | all => cases v with
      | all => rfl
      | initial k => exact (hv.2 hu.2).elim
    | initial n => cases v with
      | all => exact (hu.2 hv.2).elim
      | initial k =>
        have obs (j : ℕ) (hj : 0 < j) : j ≤ n ↔ j ≤ k := (hu.1 j hj).symm.trans (hv.1 j hj)
        have nk := obs (n+1) (by omega)
        have kn := obs (k+1) (by omega)
        congr 1; omega
  rcases classify_box A with a | e | ⟨k, _, f, l⟩
  · exact ⟨.all, a, fun _ h => unique h a⟩
  · have h : CutProfile.Describes A (.initial 0) :=
      ⟨fun j hj => ⟨fun m => (e.1 j hj m).elim, fun z => by omega⟩, e.2⟩
    exact ⟨.initial 0, h, fun _ hh => unique hh h⟩
  · have h : CutProfile.Describes A (.initial k) := ⟨f, l⟩
    exact ⟨.initial k, h, fun _ hh => unique hh h⟩

/-- Every correct classifier, irrespective of how obtained, answers ALL or
NONE on Gödel–Tarski translations. The ALL bit is exactly ML membership. -/
theorem classify_translation (C : Formula → CutProfile)
    (spec : ∀ A, CutProfile.Describes A (C A)) (B : Companion.IntFormula) :
    (C B.translate = .all ↔ B ∈ ML) ∧ (C B.translate = .initial 0 ↔ B ∉ ML) := by
  have uniq := unique_cut_profile B.translate
  have correct := spec B.translate
  by_cases h : B ∈ ML
  · have good : CutProfile.Describes B.translate .all :=
      ⟨fun j _ => (translate_mem_stage_iff j B).mpr h, (translate_mem_omega_iff B).mpr h⟩
    have eq : C B.translate = .all := uniq.unique correct good
    simp [eq, h]
  · have bad : CutProfile.Describes B.translate (.initial 0) :=
      ⟨fun j hj => ⟨fun m => (h ((translate_mem_stage_iff j B).mp m)).elim, fun z => by omega⟩,
       fun m => h ((translate_mem_omega_iff B).mp m)⟩
    have eq : C B.translate = .initial 0 := uniq.unique correct bad
    simp [eq, h]

end McKinsey.StageReadout
