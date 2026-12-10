module

public import McKinsey.Core

@[expose] public section

namespace McKinsey

/-- The letters occurring in a formula. -/
def Formula.letters : Formula → Finset ℕ
  | .atom p => {p}
  | .bot => ∅
  | .imp B C => B.letters ∪ C.letters
  | .box B => B.letters

theorem Formula.subst_congr_on {s t : ℕ → Formula} (A : Formula)
    (h : ∀ p ∈ A.letters, s p = t p) : A.subst s = A.subst t := by
  induction A with
  | bot => rfl
  | atom p => exact h p (Finset.mem_singleton_self p)
  | imp A B ha hb =>
    simp only [subst, ha (fun p hp => h p (Finset.mem_union_left _ hp)),
      hb (fun p hp => h p (Finset.mem_union_right _ hp))]
  | box A ha => exact congrArg box (ha h)

/-- Renumber the atoms to reserve all indices below k. -/
def Formula.shift (k : ℕ) (A : Formula) := A.subst (fun i => .atom (k+i))

theorem Formula.depth_shift (k : ℕ) (A : Formula) : (A.shift k).depth = A.depth := by
  induction A <;> simp_all [shift, subst, depth]

theorem Formula.le_of_mem_letters_shift {k q : ℕ} (A : Formula) :
    q ∈ (A.shift k).letters → k ≤ q := by
  induction A with
  | bot => simp [shift, subst, letters]
  | atom p => simp only [shift, subst, letters, Finset.mem_singleton]; omega
  | imp A B hA hB =>
    intro h
    exact (Finset.mem_union.mp h).elim hA hB
  | box A hA => exact hA

theorem shift_mem_iff (c k) (A : Formula) : A.shift k ∈ theory c ↔ A ∈ theory c := by
  constructor
  · intro h
    have h' := (theory_normal c).sub (fun i => Formula.atom (i-k)) h
    simpa only [Formula.shift, Formula.subst_comp, Formula.subst,
      Nat.add_sub_cancel_left, Formula.subst_id] using h'
  · exact (theory_normal c).sub _

theorem eval_shift (c k a) (A : Formula) :
    eval (theory c) a (A.shift k) ↔ eval (theory c) (fun p => a (k+p)) A := by
  induction A with
  | bot | atom => rfl
  | imp A B hA hB => exact imp_congr hA hB
  | box A _ => exact shift_mem_iff c k A

end McKinsey
