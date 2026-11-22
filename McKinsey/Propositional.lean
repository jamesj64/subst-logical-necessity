module

public import McKinsey.Rows

/-! The truth-functional fragment of the substitutional condition (Section 1). -/

@[expose] public section

namespace McKinsey
open Formula

/-- Substituting into a formula of depth zero evaluates its Boolean truth
table on the truth values of the replacement formulas. -/
theorem propositional_subst_row {v : Formula → Prop} (hc : IsClassical v)
    (s : ℕ → Formula) {A : Formula} (h : A.depth = 0) :
    v (A.subst s) ↔ row (fun p => v (s p)) A := by
  induction A with
  | atom p => rfl
  | bot => exact iff_false_intro hc.1
  | imp A B ihA ihB =>
    change max A.depth B.depth = 0 at h
    have hA : A.depth = 0 := Nat.eq_zero_of_le_zero (h ▸ Nat.le_max_left A.depth B.depth)
    have hB : B.depth = 0 := Nat.eq_zero_of_le_zero (h ▸ Nat.le_max_right A.depth B.depth)
    exact (hc.2 _ _).trans (imp_congr (ihA hA) (ihB hB))
  | box A _ => simp [depth] at h

/-- Classical valuations agreeing on their atoms agree throughout the
truth-functional fragment. -/
theorem propositional_agreement {v w : Formula → Prop}
    (hv : IsClassical v) (hw : IsClassical w) (ha : atoms v = atoms w)
    {A : Formula} (h : A.depth = 0) : v A ↔ w A := by
  have hv' : v A ↔ row (atoms v) A := by
    change v A ↔ row (fun p => v (atom p)) A
    simpa using propositional_subst_row hv atom h
  have hw' : w A ↔ row (atoms w) A := by
    change w A ↔ row (fun p => w (atom p)) A
    simpa using propositional_subst_row hw atom h
  exact hv'.trans (ha ▸ hw'.symm)

private theorem classical_truthConstant {v : Formula → Prop}
    (hc : IsClassical v) (b : Prop) : v (truthConstant b) ↔ b := by
  classical
  by_cases hb : b
  · simp [truthConstant, hb, top, neg, hc.2]
  · simp [truthConstant, hb, hc.1]

/-- For a falsifying row the *same* substitution by truth constants yields
a false instance under every classical valuation. -/
theorem falsifying_row_instance {a : Assignment} {A : Formula}
    (h : A.depth = 0) (hf : ¬row a A) :
    ∀ v, IsClassical v → ¬v (A.subst fun p => truthConstant (a p)) := by
  intro v hv hh
  have he : (fun p => v (truthConstant (a p))) = a :=
    funext (fun p => propext (classical_truthConstant hv (a p)))
  exact hf (he ▸ (propositional_subst_row hv _ h).mp hh)

/-- Purely propositional necessity is exactly classical tautologicity,
independently of which McKinsey valuation interprets the box. -/
theorem propositional_necessity_iff_tautology {v : Formula → Prop}
    (hc : IsClassical v) (hm : IsMcKinsey v) {A : Formula} (h : A.depth = 0) :
    v A.box ↔ ∀ a, row a A := by
  rw [hm]
  constructor
  · intro hall a
    by_contra hf
    exact falsifying_row_instance h hf v hc (hall _)
  · intro ht s
    exact (propositional_subst_row hc s h).mpr (ht _)

/-- Uniform substitutions in the right-hand side of (M) can introduce
arbitrarily large modal depths already when the tested formula is □p. -/
theorem substitution_depth_unbounded (p n : ℕ) :
    ∃ s : ℕ → Formula, (((atom p).box).subst s).depth = n + 1 := by
  let boxes : ℕ → Formula := fun k => Nat.rec (atom p) (fun _ A => A.box) k
  have hd (k : ℕ) : (boxes k).depth = k := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (· + 1) ih
  exact ⟨fun _ => boxes n, congrArg (· + 1) (hd n)⟩

end McKinsey
