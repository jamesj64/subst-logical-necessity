module

public import McKinsey.Core

@[expose] public section

namespace McKinsey

namespace Formula

def allList (f : α → Formula) : List α → Formula
  | [] => top
  | i :: is => conj (f i) (allList f is)

def anyList (f : α → Formula) : List α → Formula
  | [] => bot
  | i :: is => disj (f i) (anyList f is)

noncomputable def allOf (s : Finset α) (f : α → Formula) : Formula :=
  allList f s.toList

noncomputable def anyOf (s : Finset α) (f : α → Formula) : Formula :=
  anyList f s.toList

@[simp] theorem depth_neg (A : Formula) : A.neg.depth = A.depth := by
  simp [neg, depth]
@[simp] theorem depth_conj (A B : Formula) : (conj A B).depth = max A.depth B.depth := by
  simp [conj, depth]
@[simp] theorem depth_disj (A B : Formula) : (disj A B).depth = max A.depth B.depth := by
  simp [disj, depth]
@[simp] theorem depth_dia (A : Formula) : A.dia.depth = A.depth + 1 := by
  simp [dia, depth]
@[simp] theorem depth_top : top.depth = 0 := rfl

theorem depth_allOf_le {s : Finset α} {f : α → Formula} {n : ℕ}
    (h : ∀ i ∈ s, (f i).depth ≤ n) : (allOf s f).depth ≤ n := by
  suffices aux : ∀ l : List α, (∀ i ∈ l, (f i).depth ≤ n) → (allList f l).depth ≤ n by
    exact aux s.toList (by simpa using h)
  intro l
  induction l with
  | nil => simp [allList]
  | cons i l ih =>
    intro hl
    simp only [allList, depth_conj, max_le_iff]
    exact ⟨hl i (by simp), ih (fun j hj => hl j (by simp [hj]))⟩

theorem depth_anyOf_le {s : Finset α} {f : α → Formula} {n : ℕ}
    (h : ∀ i ∈ s, (f i).depth ≤ n) : (anyOf s f).depth ≤ n := by
  suffices aux : ∀ l : List α, (∀ i ∈ l, (f i).depth ≤ n) → (anyList f l).depth ≤ n by
    exact aux s.toList (by simpa using h)
  intro l
  induction l with
  | nil => simp [anyList, depth]
  | cons i l ih =>
    intro hl
    simp only [anyList, depth_disj, max_le_iff]
    exact ⟨hl i (by simp), ih (fun j hj => hl j (by simp [hj]))⟩

end Formula

open Formula

@[simp] theorem sat_allOf (V : Model) (z : Point) (s : Finset α) (f : α → Formula) :
    Sat V z (allOf s f) ↔ ∀ i ∈ s, Sat V z (f i) := by
  suffices aux : ∀ l : List α, Sat V z (Formula.allList f l) ↔ ∀ i ∈ l, Sat V z (f i) by
    simpa [allOf] using aux s.toList
  intro l
  induction l with
  | nil => simp [Formula.allList, top, neg, Sat]
  | cons i l ih => simp [Formula.allList, sat_conj, ih]

@[simp] theorem sat_anyOf (V : Model) (z : Point) (s : Finset α) (f : α → Formula) :
    Sat V z (anyOf s f) ↔ ∃ i ∈ s, Sat V z (f i) := by
  suffices aux : ∀ l : List α, Sat V z (Formula.anyList f l) ↔ ∃ i ∈ l, Sat V z (f i) by
    simpa [anyOf] using aux s.toList
  intro l
  induction l with
  | nil => simp [Formula.anyList]
  | cons i l ih => simp [Formula.anyList, sat_disj, ih]

@[simp] theorem eval_allOf (Γ : Logic) (a : Assignment) (s : Finset α) (f : α → Formula) :
    eval Γ a (allOf s f) ↔ ∀ i ∈ s, eval Γ a (f i) := by
  suffices aux : ∀ l : List α, eval Γ a (Formula.allList f l) ↔ ∀ i ∈ l, eval Γ a (f i) by
    simpa [allOf] using aux s.toList
  intro l
  induction l with
  | nil => simp [Formula.allList, top, neg, eval]
  | cons i l ih => simp [Formula.allList, eval_conj, ih]

@[simp] theorem eval_anyOf (Γ : Logic) (a : Assignment) (s : Finset α) (f : α → Formula) :
    eval Γ a (anyOf s f) ↔ ∃ i ∈ s, eval Γ a (f i) := by
  suffices aux : ∀ l : List α, eval Γ a (Formula.anyList f l) ↔ ∃ i ∈ l, eval Γ a (f i) by
    simpa [anyOf] using aux s.toList
  intro l
  induction l with
  | nil => simp [Formula.anyList]
  | cons i l ih => simp [Formula.anyList, eval_disj, ih]

end McKinsey
