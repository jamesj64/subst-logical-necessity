module

public import McKinsey.Amalgamation
public import McKinsey.Cone
public import McKinsey.Encoding

/-! The countermodel-to-substitution argument and the depth-three witness. -/
@[expose] public section

namespace McKinsey

/-- A single simultaneous substitution. For each atom take the disjunction
of the fibers of the target worlds at which that atom holds. -/
noncomputable def witnessSubst (r : Point) (pol : Bool) (M : Model) (p : ℕ) : Formula := by
  classical
  exact Formula.anyOf ((conePoints r).filter (M p)) (fiber r pol)

theorem depth_witnessSubst (r pol M p) : (witnessSubst r pol M p).depth ≤ 3 := by
  apply Formula.depth_anyOf_le
  exact fun t _ => depth_fiber_le r pol t

theorem witness_truth (r : Point) (pol : Bool) (M V : Model) (z : Point) (A : Formula) :
    Sat V z (A.subst (witnessSubst r pol M)) ↔ Sat M (encodedMap r pol V z) A := by
  classical
  induction A generalizing z with
  | atom p =>
    change Sat V z (witnessSubst r pol M p) ↔ M p (encodedMap r pol V z)
    simp only [witnessSubst, sat_anyOf, Finset.mem_filter, mem_conePoints]
    constructor
    · rintro ⟨t, ⟨ht, hp⟩, h⟩
      rwa [(sat_fiber r pol V z t ht).mp h]
    · intro hp
      have ht := encodedMap_range r pol V z
      exact ⟨_, ⟨ht, hp⟩, (sat_fiber r pol V z _ ht).mpr rfl⟩
  | bot => rfl
  | imp A B ha hb => simp only [Formula.subst, sat_imp, ha, hb]
  | box A ih =>
    simp only [Formula.subst, sat_box]
    constructor
    · intro h t ht
      obtain ⟨y, hy, rfl⟩ := encodedMap_back r pol V ht
      exact (ih y).mp (h y hy)
    · intro h y hy
      exact (ih y).mpr (h _ (encodedMap_forth r pol V hy))

/-- For each missing theorem, one bounded-depth instance fails at the
prescribed atomic assignment. Restricting to the falsifying world's cone
makes that very world the target root. -/
theorem false_instance_by_stage {k : Bool} {A : Formula} (a : Assignment) (h : A ∉ theory k) :
    ∃ s : ℕ → Formula, (∀ p, (s p).depth ≤ if k then 3 else 2) ∧ ¬eval (theory k) a (A.subst s) := by
  classical
  change ¬∀ M r, Allowed k r → Sat M r A at h
  push Not at h
  obtain ⟨M, r, hr, hf⟩ := h
  let pol := orient r a
  let s := witnessSubst r pol M
  have hvalid : Formula.imp (fiber r pol r) (.neg (A.subst s)) ∈ theory k := by
    intro V z _ hz hs
    have hroot := (sat_fiber r pol V z r (Sees.refl r)).mp hz
    have hsat := (witness_truth r pol M V z A).mp hs
    exact hf (hroot ▸ hsat)
  refine ⟨s, ?_, (valid_eval k a hvalid) (eval_root_fiber k r a hr)⟩
  cases k with
  | true => exact depth_witnessSubst r pol M
  | false =>
    intro p
    apply Formula.depth_anyOf_le
    exact fun t _ => depth_passive_fiber_le (hr.resolve_left (by decide)) pol t

theorem false_instance {k : Bool} {A : Formula} (a : Assignment) (h : A ∉ theory k) :
    ∃ s : ℕ → Formula, (∀ p, (s p).depth ≤ 3) ∧ ¬eval (theory k) a (A.subst s) := by
  obtain ⟨s, hd, hf⟩ := false_instance_by_stage a h
  exact ⟨s, fun p => (hd p).trans (by cases k <;> decide), hf⟩

/-- The full McKinsey biconditional holds in both canonical interpretations. -/
theorem canonical_mckinsey (k : Bool) (a : Assignment) : IsMcKinsey (eval (theory k) a) := by
  intro A
  change A ∈ theory k ↔ _
  constructor
  · exact fun h s => valid_eval k a ((theory_normal k).sub s h)
  · intro ha
    by_contra hf
    obtain ⟨s, _, h⟩ := false_instance a hf
    exact h (ha s)

/-- Corollary 5. -/
theorem depth_of_witnesses (a : Assignment) (C : Formula) (h : eval L a C.dia) :
    ∃ s : ℕ → Formula, (∀ p, (s p).depth ≤ 3) ∧ eval L a (C.subst s) := by
  classical
  change C.neg ∉ L at h
  obtain ⟨s, hd, hs⟩ := false_instance a h
  exact ⟨s, hd, Classical.byContradiction hs⟩

/-- At the Medvedev stage every possibility has a depth-two witness. -/
theorem med_depth_two_witnesses (a : Assignment) (C : Formula) (h : eval Med a C.dia) :
    ∃ s : ℕ → Formula, (∀ p, (s p).depth ≤ 2) ∧ eval Med a (C.subst s) := by
  classical
  change C.neg ∉ Med at h
  obtain ⟨s, hd, hs⟩ := false_instance_by_stage (k := false) a h
  exact ⟨s, hd, Classical.byContradiction hs⟩

end McKinsey
