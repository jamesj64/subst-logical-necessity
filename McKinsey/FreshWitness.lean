module

public import McKinsey.Witness
public import McKinsey.SyntaxSupport
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

namespace McKinsey

/-- The witness can fix every letter outside the tested formula and use
only fresh letters in each actual replacement, as in the paper. -/
theorem false_instance_fresh {c : Bool} {A : Formula} (a : Assignment) (h : A ∉ theory c) :
    ∃ s : ℕ → Formula,
      (∀ p, (s p).depth ≤ 3) ∧
      (∀ p ∉ A.letters, s p = .atom p) ∧
      (∀ p ∈ A.letters, Disjoint A.letters (s p).letters) ∧
      ¬ eval (theory c) a (A.subst s) := by
  classical
  let k := A.letters.sup id + 1
  obtain ⟨t, hd, hf⟩ := false_instance (fun p => a (k+p)) h
  let s (p : ℕ) := if p ∈ A.letters then (t p).shift k else Formula.atom p
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · intro p
    by_cases hp : p ∈ A.letters <;> simp [s, hp, Formula.depth_shift, hd, Formula.depth]
  · intro p hp
    simp [s, hp]
  · intro p hp
    rw [Finset.disjoint_left]
    intro q hq hq'
    have hlo := (t p).le_of_mem_letters_shift (k := k) (q := q) (by simpa [s, hp] using hq')
    have hhi : q ≤ A.letters.sup id := Finset.le_sup (f := id) hq
    omega
  · have he : A.subst s = (A.subst t).shift k := by
      rw [Formula.shift, Formula.subst_comp]
      exact A.subst_congr_on (by intro p hp; simp [s, hp, Formula.shift])
    rw [he, eval_shift]
    exact hf

end McKinsey
