module

public import McKinsey.FiniteSyntax

/-! Boolean rows of modal substitutions, and Bacon–Fine's subset-lifting lemma.
At an atomic substitution by truth constants every box acts as the identity.
The image of a substitution consists of the partition cells realized by these rows. -/
@[expose] public section

namespace McKinsey
open Formula

def row (a : Assignment) : Formula → Prop
  | .atom p => a p
  | .bot => False
  | .imp B C => row a B → row a C
  | .box B => row a B

theorem row_subst (a : Assignment) (s : ℕ → Formula) (B : Formula) :
    row a (B.subst s) ↔ row (fun p => row a (s p)) B := by
  induction B with
  | atom p => rfl
  | bot => rfl
  | imp B C hB hC => simp only [subst, row, hB, hC]
  | box B hB => exact hB

theorem const_sat_iff_row (a : Assignment) (B : Formula) (z : Point) :
    Sat (fun p _ => a p) z B ↔ row a B := by
  induction B generalizing z with
  | atom p => rfl
  | bot => rfl
  | imp B C hB hC => simp only [Sat, row, hB, hC]
  | box B hB =>
    exact ⟨fun h => (hB z).mp (h z (Sees.refl z)), fun h t _ => (hB t).mpr h⟩

theorem row_anyOf {α : Type*} (a : Assignment) (X : Finset α) (B : α → Formula) :
    row a (anyOf X B) ↔ ∃ i ∈ X, row a (B i) := by
  simp only [← const_sat_iff_row a _ (endpoint 0), sat_anyOf]

def RowPartition (X : Finset ℕ) (A : ℕ → Formula) : Prop :=
  ∀ a, ∃! i, i ∈ X ∧ row a (A i)

noncomputable def rowImage (X : Finset ℕ) (A : ℕ → Formula) (s : ℕ → Formula) : Finset ℕ :=
  open Classical in X.filter fun i => ∃ a, row a ((A i).subst s)

@[simp] theorem mem_rowImage {X : Finset ℕ} {A s : ℕ → Formula} {i : ℕ} :
    i ∈ rowImage X A s ↔ i ∈ X ∧ ∃ a, row a ((A i).subst s) := by
  classical
  simp [rowImage]

theorem rowImage_nonempty {X : Finset ℕ} {A : ℕ → Formula} (hP : RowPartition X A)
    (s : ℕ → Formula) : (rowImage X A s).Nonempty := by
  obtain ⟨i, ⟨hi, hr⟩, _⟩ := hP (fun p => row (fun _ => False) (s p))
  exact ⟨i, mem_rowImage.mpr ⟨hi, _, (row_subst _ _ _).mpr hr⟩⟩

theorem rowImage_mono (X : Finset ℕ) (A s t : ℕ → Formula) :
    rowImage X A (fun p => (s p).subst t) ⊆ rowImage X A s := by
  intro i hi
  obtain ⟨hiX, a, ha⟩ := mem_rowImage.mp hi
  refine mem_rowImage.mpr ⟨hiX, fun p => row a (t p), ?_⟩
  simpa only [row_subst] using ha

noncomputable def truthConstant (b : Prop) : Formula := open Classical in if b then top else bot

@[simp] theorem row_truthConstant (a : Assignment) (b : Prop) : row a (truthConstant b) ↔ b := by
  classical
  by_cases h : b <;> simp [truthConstant, h, top, neg, row]

@[simp] theorem subst_truthConstant (b : Prop) (s : ℕ → Formula) :
    (truthConstant b).subst s = truthConstant b := by
  classical
  by_cases h : b <;> simp [truthConstant, h, top, neg, subst]

private theorem grounded_fixed (a : Assignment) (s : ℕ → Formula) (B : Formula) :
    (B.subst (fun p => truthConstant (a p))).subst s = B.subst (fun p => truthConstant (a p)) := by
  induction B with
  | atom p => exact subst_truthConstant _ _
  | bot => rfl
  | imp B C hB hC => simp only [subst, hB, hC]
  | box B hB => simp only [subst, hB]

theorem grounded_row {v : Formula → Prop} (hc : IsClassical v) (hm : IsMcKinsey v)
    (a : Assignment) (B : Formula) :
    v (B.subst (fun p => truthConstant (a p))) ↔ row a B := by
  classical
  induction B with
  | atom p =>
    by_cases h : a p
    · simp [truthConstant, subst, h, top, neg, hc.2, row]
    · simp [truthConstant, subst, h, hc.1, row]
  | bot => exact iff_false_intro hc.1
  | imp B C hB hC => simp only [subst, hc.2, row, hB, hC]
  | box B hB =>
    simp only [subst, row, hm _, grounded_fixed, hB]
    exact ⟨fun h => h Formula.atom, fun h _ => h⟩

theorem mck_dia_iff {v : Formula → Prop} (hc : IsClassical v) (hm : IsMcKinsey v)
    (B : Formula) : v B.dia ↔ ∃ s, v (B.subst s) := by
  classical
  simp [dia, neg, hc.2, hc.1, hm _, subst]

theorem diaBox_iff_row {v : Formula → Prop} (hc : IsClassical v) (hm : IsMcKinsey v)
    (B : Formula) : v B.box.dia ↔ ∃ a, row a B := by
  rw [mck_dia_iff hc hm]
  constructor
  · rintro ⟨s, hs⟩
    let zero : Assignment := fun _ => False
    have hg := (hm (B.subst s)).mp hs (fun p => truthConstant (zero p))
    exact ⟨fun p => row zero (s p), (row_subst _ _ _).mp ((grounded_row hc hm _ _).mp hg)⟩
  · rintro ⟨a, ha⟩
    refine ⟨fun p => truthConstant (a p), (hm _).mpr (fun t => ?_)⟩
    rw [grounded_fixed]
    exact (grounded_row hc hm _ _).mpr ha

/-! To cut the image down to Z, guard each atom with the disjunction of the
selected cells. Rows already in Z pass through. All other rows are replaced
by a fixed row in Z. Only simultaneous substitution is used. -/
private def mux (g yes no : Formula) := disj (conj g yes) (conj g.neg no)

private theorem row_mux (a : Assignment) (g yes no : Formula) [Decidable (row a g)] :
    row a (mux g yes no) ↔ if row a g then row a yes else row a no := by
  classical
  by_cases h : row a g <;> simp [mux, disj, conj, neg, row, h]

theorem rowImage_back {X Z : Finset ℕ} {A : ℕ → Formula} (hP : RowPartition X A)
    (s : ℕ → Formula) (hZ : Z.Nonempty) (hsub : Z ⊆ rowImage X A s) :
    ∃ t, rowImage X A (fun p => (s p).subst t) = Z := by
  classical
  obtain ⟨i₀, hi₀⟩ := hZ
  obtain ⟨hi₀X, a₀, ha₀⟩ := mem_rowImage.mp (hsub hi₀)
  let guard := anyOf Z (fun i => (A i).subst s)
  let t (p : ℕ) := mux guard (.atom p) (truthConstant (a₀ p))
  have hg (a : Assignment) : row a guard ↔ ∃ i ∈ Z, row a ((A i).subst s) :=
    row_anyOf _ _ _
  have hpass (a : Assignment) (h : row a guard) : (fun p => row a (t p)) = a := by
    funext p
    exact propext (by simp [t, row_mux, h, row])
  have hfall (a : Assignment) (h : ¬row a guard) : (fun p => row a (t p)) = a₀ := by
    funext p
    exact propext (by simp [t, row_mux, h])
  have hcomp (a : Assignment) (i : ℕ) :
      row a ((A i).subst (fun p => (s p).subst t)) ↔
        row (fun p => row a (t p)) ((A i).subst s) := by
    simp only [row_subst]
  have unique (a : Assignment) {i j : ℕ} (hi : i ∈ X) (hj : j ∈ X)
      (ri : row a ((A i).subst s)) (rj : row a ((A j).subst s)) : i = j :=
    (hP _).unique ⟨hi, (row_subst _ _ _).mp ri⟩ ⟨hj, (row_subst _ _ _).mp rj⟩
  refine ⟨t, Finset.ext fun i => ⟨?_, ?_⟩⟩
  · intro hi
    obtain ⟨hiX, a, ha⟩ := mem_rowImage.mp hi
    have hr := (hcomp a i).mp ha
    by_cases hg' : row a guard
    · rw [hpass _ hg'] at hr
      obtain ⟨j, hj, rj⟩ := (hg a).mp hg'
      rwa [unique a hiX (mem_rowImage.mp (hsub hj)).1 hr rj]
    · rw [hfall _ hg'] at hr
      rwa [unique a₀ hiX hi₀X hr ha₀]
  · intro hi
    obtain ⟨hiX, a, ha⟩ := mem_rowImage.mp (hsub hi)
    refine mem_rowImage.mpr ⟨hiX, a, (hcomp a i).mpr ?_⟩
    rwa [hpass a ((hg _).mpr ⟨i, hi, ha⟩)]

end McKinsey
