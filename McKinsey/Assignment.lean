module

public import McKinsey.External

/-! Attainability at one assignment suffices for attainability at all of them.
The change of assignment is the literal substitution of Bevan, Proposition 7.
This identifies the attainable theories with the fixed points, and characterizes
when external validity is itself attainable. -/

@[expose] public section

namespace McKinsey
open Formula

private theorem eval_meta_iff (Γ : Logic) (A : Formula) :
    A ∈ metaLogic Γ ↔ ∀ a s, eval Γ a (A.subst s) := by
  refine ⟨fun h a => h _ (eval_classical Γ a) rfl, ?_⟩
  intro h v hc hΓ
  have hv := classical_determined hc
  rw [hΓ] at hv
  exact fun s => hv ▸ h (atoms v) s

/-- Every attained boxed theory is a normal modal logic. -/
theorem boxedTheory_normal {v : Formula → Prop} (hc : IsClassical v) (hm : IsMcKinsey v) :
    IsNormal (boxedTheory v) where
  taut h := (hm _).mpr (valM_normal.taut h v hc hm)
  K A B := (hm _).mpr (valM_normal.K A B v hc hm)
  mp hA hAB := (hm _).mpr fun s => (hc.2 ..).mp ((hm _).mp hAB s) ((hm _).mp hA s)
  nec hA := (hm _).mpr fun s => (hm _).mpr fun t => by
    rw [subst_comp]
    exact (hm _).mp hA _
  sub s hA := (hm _).mpr fun t => by
    rw [subst_comp]
    exact (hm _).mp hA _

private theorem normal_of_fixed {Γ : Logic} (hf : metaLogic Γ = Γ) : IsNormal Γ := by
  have mem (A : Formula) : A ∈ Γ ↔ ∀ a s, eval Γ a (A.subst s) :=
    by simpa only [hf] using eval_meta_iff Γ A
  have mp {A B : Formula} (ha : A ∈ Γ) (hi : imp A B ∈ Γ) : B ∈ Γ :=
    (mem _).mpr fun a s => (mem _).mp hi a s ((mem _).mp ha a s)
  have sub {A : Formula} (s : ℕ → Formula) (ha : A ∈ Γ) : A.subst s ∈ Γ :=
    (mem _).mpr fun a t => by rw [subst_comp]; exact (mem _).mp ha a _
  exact {
    taut := fun h => (mem _).mpr fun a s => h (fun B => eval Γ a (B.subst s))
      ⟨id, fun _ _ => Iff.rfl⟩
    K := fun _ _ => (mem _).mpr fun _ _ hAB hA => mp hA hAB
    mp := mp
    nec := fun h => (mem _).mpr fun _ s => sub s h
    sub := sub }

/-- Flip exactly the atoms on which the two assignments disagree. -/
private noncomputable def flip (a b : Assignment) (p : ℕ) : Formula :=
  open Classical in if a p ↔ b p then atom p else (atom p).neg

private theorem arrow_mono {Γ : Logic} (hn : IsNormal Γ) {A B C D : Formula}
    (ha : imp C A ∈ Γ) (hb : imp B D ∈ Γ) : imp (imp A B) (imp C D) ∈ Γ := by
  apply hn.mp hb
  apply hn.mp ha
  apply hn.taut
  intro v hv
  simp only [hv.2]
  tauto

private theorem flip_twice {Γ : Logic} (hn : IsNormal Γ) (a b : Assignment) (A : Formula) :
    let A' := (A.subst (flip a b)).subst (flip a b)
    imp A' A ∈ Γ ∧ imp A A' ∈ Γ := by
  classical
  induction A with
  | atom p =>
    by_cases he : a p ↔ b p <;> constructor <;> apply hn.taut <;> intro v hv <;>
      simp [subst, flip, he, neg, hv.2, hv.1]
  | bot => exact ⟨hn.taut (fun _ hv => (hv.2 ..).mpr id), hn.taut (fun _ hv => (hv.2 ..).mpr id)⟩
  | imp A B ha hb => exact ⟨arrow_mono hn ha.2 hb.1, arrow_mono hn ha.1 hb.2⟩
  | box A ha => exact ⟨hn.mp (hn.nec ha.1) (hn.K ..), hn.mp (hn.nec ha.2) (hn.K ..)⟩

/-- Bevan's literal substitution transports every formula between assignments. -/
private theorem eval_flip {Γ : Logic} (hn : IsNormal Γ) (a b : Assignment) (A : Formula) :
    eval Γ a (A.subst (flip a b)) ↔ eval Γ b A := by
  classical
  induction A with
  | atom p => by_cases h₁ : a p <;> by_cases h₂ : b p <;> simp [subst, flip, h₁, h₂]
  | bot => rfl
  | imp A B ha hb => exact imp_congr ha hb
  | box A => exact ⟨fun h => hn.mp (hn.sub (flip a b) h) (flip_twice hn a b A).1,
      hn.sub (flip a b)⟩

private theorem all_instances_transfer {Γ : Logic} (hn : IsNormal Γ) (a b : Assignment)
    (A : Formula) (ha : ∀ s, eval Γ a (A.subst s)) (s : ℕ → Formula) : eval Γ b (A.subst s) := by
  apply (eval_flip hn a b _).mp
  rw [subst_comp]
  exact ha _

/-- Changing the atomic assignment preserves the depth bound on a falsifying
instance. Postcomposition with a literal substitution changes no modal depth. -/
theorem transfer_false_witness {Γ : Logic} (hn : IsNormal Γ) (a b : Assignment)
    {A : Formula} {d : ℕ} (s : ℕ → Formula) (hs : ∀ p, (s p).depth ≤ d)
    (hf : ¬ eval Γ b (A.subst s)) :
    ∃ t : ℕ → Formula, (∀ p, (t p).depth ≤ d) ∧ ¬ eval Γ a (A.subst t) := by
  classical
  have unchanged (B : Formula) : (B.subst (flip a b)).depth = B.depth := by
    induction B with
    | atom p => by_cases h : a p ↔ b p <;> simp [flip, subst, h, depth]
    | bot => rfl
    | imp B C ihB ihC => simp only [subst, depth, ihB, ihC]
    | box B ih => simp only [subst, depth, ih]
  refine ⟨fun p => (s p).subst (flip a b), fun p => (unchanged _).le.trans (hs p), ?_⟩
  rw [← subst_comp]
  exact fun h => hf ((eval_flip hn a b _).mp h)

/-- Every classical McKinsey valuation's boxed theory works over every assignment. -/
theorem assignment_independence {v : Formula → Prop} (hc : IsClassical v) (hm : IsMcKinsey v)
    (a : Assignment) : IsMcKinsey (eval (boxedTheory v) a) := by
  have hn := boxedTheory_normal hc hm
  have hv := classical_determined hc
  intro A
  change v (box A) ↔ _
  rw [hm A]
  constructor
  · intro h
    apply all_instances_transfer hn (atoms v) a A
    intro s
    exact hv ▸ h s
  · intro h s
    exact hv ▸ all_instances_transfer hn a (atoms v) A h s

/-- Bevan's fixed-point criterion, now also in the direction from a fixed
point to a McKinsey interpretation at each prescribed assignment. -/
theorem fixed_iff_every_assignment {Γ : Logic} :
    metaLogic Γ = Γ ↔ ∀ a, IsMcKinsey (eval Γ a) := by
  refine ⟨fun hf a A => ?_, metaLogic_fixed_of_extensions⟩
  change A ∈ Γ ↔ _
  have hmem : A ∈ Γ ↔ ∀ b s, eval Γ b (A.subst s) := by simpa only [hf] using eval_meta_iff Γ A
  exact hmem.trans ⟨fun h => h a, fun h b => all_instances_transfer (normal_of_fixed hf) a b A h⟩

/-- For each prescribed assignment, attainable theories are exactly the fixed points. -/
theorem attainable_iff_fixed (a : Assignment) (Γ : Logic) : Γ ∈ attainable a ↔ metaLogic Γ = Γ := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact fixed_iff_every_assignment.mpr (assignment_independence hv.1 hv.2.1)
  · intro h
    exact ⟨eval Γ a, ⟨eval_classical .., fixed_iff_every_assignment.mp h a, rfl⟩, rfl⟩

/-- External validity is the greatest lower bound of the fixed points of the meta-logic operator. -/
theorem external_isGLB_fixed : IsGLB {Γ : Logic | metaLogic Γ = Γ} ValM := by
  constructor
  · intro Γ hΓ A hA
    have hm := fixed_iff_every_assignment.mp hΓ (fun _ => False)
    exact (hm A).mpr (hA _ (eval_classical ..) hm)
  · intro Λ hΛ A hA v hc hm
    have hfix := fixed_iff_every_assignment.mpr (assignment_independence hc hm)
    exact (hm A).mp (hΛ hfix hA)

/-- The fixed points have a least member exactly when external validity is itself a fixed point. -/
theorem least_fixed_iff_external_fixed :
    (∃ Γ, IsLeast {Δ : Logic | metaLogic Δ = Δ} Γ) ↔ metaLogic ValM = ValM := by
  constructor
  · rintro ⟨Γ, hΓ⟩
    have he := Set.Subset.antisymm (external_isGLB_fixed.2 hΓ.2) (external_isGLB_fixed.1 hΓ.1)
    exact he ▸ hΓ.1
  · intro h
    exact ⟨ValM, h, external_isGLB_fixed.1⟩

end McKinsey
