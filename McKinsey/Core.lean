module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.ByContra

@[expose] public section

namespace McKinsey

inductive Formula where
  | atom (p : ℕ)
  | bot
  | imp (A B : Formula)
  | box (A : Formula)
  deriving DecidableEq, Repr

namespace Formula
def neg (A : Formula) := imp A bot
def top := neg bot
def conj (A B : Formula) := neg (imp A (neg B))
def disj (A B : Formula) := imp (neg A) B
def dia (A : Formula) := neg (box (neg A))
def theta (A : Formula) := imp (box (imp A (box A))) A
def grz (A : Formula) := imp (box (theta A)) A
def subst (s : ℕ → Formula) : Formula → Formula
  | atom p => s p
  | bot => bot
  | imp A B => imp (subst s A) (subst s B)
  | box A => box (subst s A)
def depth : Formula → ℕ
  | atom _ | bot => 0
  | imp A B => max A.depth B.depth
  | box A => A.depth + 1
end Formula

abbrev Logic := Set Formula
abbrev Assignment := ℕ → Prop

def eval (Γ : Logic) (a : Assignment) : Formula → Prop
  | .atom p => a p
  | .bot => False
  | .imp A B => eval Γ a A → eval Γ a B
  | .box A => A ∈ Γ

def IsMcKinsey (v : Formula → Prop) := ∀ A, v (.box A) ↔ ∀ s, v (A.subst s)
def IsClassical (v : Formula → Prop) := ¬v .bot ∧ ∀ A B, v (.imp A B) ↔ (v A → v B)

def Dup (Y H : Finset ℕ) := ∃ u, Y = {u} ∧ H = {u}

structure Point where
  Y : Finset ℕ
  H : Finset ℕ
  nonempty : Y.Nonempty
  active_le : H ⊆ Y
  bit : Bool
  bit_ok : bit = true → Dup Y H
  deriving DecidableEq

def Sees (z t : Point) := t.Y ⊆ z.Y ∧ t.H ⊆ z.H

def endpoint (u : ℕ) : Point :=
  ⟨{u}, ∅, by simp, by simp, false, by simp⟩
def active (u : ℕ) (b : Bool) : Point :=
  ⟨{u}, {u}, by simp, by simp, b, fun _ => ⟨u, rfl, rfl⟩⟩

abbrev Model := ℕ → Point → Prop

def Sat (V : Model) (z : Point) : Formula → Prop
  | .atom p => V p z
  | .bot => False
  | .imp A B => Sat V z A → Sat V z B
  | .box A => ∀ t, Sees z t → Sat V t A

/-- A cone is an F(X,T) frame. Passive cones are exactly the finite Medvedev frames. -/
def Allowed (clusters : Bool) (z : Point) : Prop := clusters = true ∨ z.H = ∅
def theory (clusters : Bool) : Logic := {A | ∀ V z, Allowed clusters z → Sat V z A}
abbrev L := theory true
abbrev Med := theory false

theorem point_ext {z t : Point} (hY : z.Y = t.Y) (hH : z.H = t.H)
    (hb : z.bit = t.bit) : z = t := by
  cases z; cases t; congr

@[refl] theorem Sees.refl (z : Point) : Sees z z := ⟨fun _ h => h, fun _ h => h⟩
theorem Sees.trans {x y z : Point} (h : Sees x y) (k : Sees y z) : Sees x z :=
  ⟨fun _ ha => h.1 (k.1 ha), fun _ ha => h.2 (k.2 ha)⟩
theorem Allowed.mono {k x y} (h : Allowed k x) (r : Sees x y) : Allowed k y := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (Finset.subset_empty.mp (h ▸ r.2))

@[simp] theorem sat_atom (V z p) : Sat V z (.atom p) ↔ V p z := Iff.rfl
@[simp] theorem sat_bot (V z) : ¬Sat V z .bot := id
@[simp] theorem sat_imp (V z A B) : Sat V z (.imp A B) ↔ (Sat V z A → Sat V z B) := Iff.rfl
theorem sat_box (V z A) : Sat V z (.box A) ↔ ∀ t, Sees z t → Sat V t A := Iff.rfl
@[simp] theorem sat_neg (V z A) : Sat V z (.neg A) ↔ ¬ Sat V z A := Iff.rfl
@[simp] theorem sat_conj (V z A B) : Sat V z (.conj A B) ↔ Sat V z A ∧ Sat V z B := by
  classical
  simp [Formula.conj]
@[simp] theorem sat_disj (V z A B) : Sat V z (.disj A B) ↔ Sat V z A ∨ Sat V z B := by
  classical
  simp [Formula.disj, imp_iff_not_or]
@[simp] theorem sat_top (V z) : Sat V z .top := by simp [Formula.top]
@[simp] theorem sat_dia (V z A) : Sat V z (.dia A) ↔ ∃ t, Sees z t ∧ Sat V t A := by
  classical
  simp [Formula.dia, sat_box]
@[simp] theorem eval_atom (Γ a p) : eval Γ a (.atom p) ↔ a p := Iff.rfl
@[simp] theorem eval_bot (Γ a) : ¬eval Γ a .bot := id
@[simp] theorem eval_imp (Γ a A B) : eval Γ a (.imp A B) ↔ (eval Γ a A → eval Γ a B) := Iff.rfl
@[simp] theorem eval_box (Γ a A) : eval Γ a (.box A) ↔ A ∈ Γ := Iff.rfl
@[simp] theorem eval_neg (Γ a A) : eval Γ a (.neg A) ↔ ¬ eval Γ a A := Iff.rfl
@[simp] theorem eval_conj (Γ a A B) : eval Γ a (.conj A B) ↔ eval Γ a A ∧ eval Γ a B := by
  classical
  simp [Formula.conj]
@[simp] theorem eval_disj (Γ a A B) : eval Γ a (.disj A B) ↔ eval Γ a A ∨ eval Γ a B := by
  classical
  simp [Formula.disj, imp_iff_not_or]
@[simp] theorem eval_top (Γ a) : eval Γ a .top := by simp [Formula.top]
theorem eval_dia_theory (k a A) : eval (theory k) a (.dia A) ↔
    ∃ V z, Allowed k z ∧ Sat V z A := by
  classical
  simp [Formula.dia, theory]

@[simp] theorem Formula.subst_id (A : Formula) : A.subst Formula.atom = A := by
  induction A <;> simp [subst, *]
theorem Formula.subst_comp (s t : ℕ → Formula) (A : Formula) :
    (A.subst s).subst t = A.subst (fun p => (s p).subst t) := by
  induction A <;> simp [subst, *]

theorem sat_subst (V : Model) (s : ℕ → Formula) (z : Point) (A : Formula) :
    Sat V z (A.subst s) ↔ Sat (fun p t => Sat V t (s p)) z A := by
  induction A generalizing z with
  | atom | bot => rfl
  | imp A B ha hb => simp only [Formula.subst, sat_imp, ha, hb]
  | box A h => simp only [Formula.subst, sat_box, h]

def boxedTheory (v : Formula → Prop) : Logic := {A | v (.box A)}
def atoms (v : Formula → Prop) : Assignment := fun p => v (.atom p)

theorem eval_classical (Γ a) : IsClassical (eval Γ a) :=
  ⟨id, fun _ _ => Iff.rfl⟩

theorem classical_determined {v : Formula → Prop} (h : IsClassical v) :
    v = eval (boxedTheory v) (atoms v) := by
  funext A
  apply propext
  induction A with
  | atom | box => rfl
  | bot => exact iff_false_intro h.1
  | imp A B ha hb => rw [h.2, eval_imp, ha, hb]

structure IsNormal (Γ : Logic) : Prop where
  taut {A} : (∀ v, IsClassical v → v A) → A ∈ Γ
  K (A B) : Formula.imp (.box (.imp A B)) (.imp (.box A) (.box B)) ∈ Γ
  mp {A B} : A ∈ Γ → Formula.imp A B ∈ Γ → B ∈ Γ
  nec {A} : A ∈ Γ → Formula.box A ∈ Γ
  sub {A} (s : ℕ → Formula) : A ∈ Γ → A.subst s ∈ Γ

theorem theory_normal (k : Bool) : IsNormal (theory k) where
  taut h V z _ := h (Sat V z) ⟨id, fun _ _ => Iff.rfl⟩
  K _ _ _ _ _ hi ha t ht := hi t ht (ha t ht)
  mp h hi V z hz := hi V z hz (h V z hz)
  nec h V _ hz t ht := h V t (hz.mono ht)
  sub s h V z hz := (sat_subst V s z _).mpr (h _ z hz)

theorem L_subset_Med : L ⊆ Med := fun _ h V z _ => h V z (Or.inl rfl)

end McKinsey
