module

public import McKinsey.FiniteSyntax

@[expose] public section

namespace McKinsey

open Formula
noncomputable section
open Classical

/-- Read the first true selector. The default also covers the all-false row.
Selector letters start at one so that letter zero can label the copies. -/
def chooseList (d : ℕ) (a : Assignment) : List ℕ → ℕ
  | [] => d
  | j :: js => if a (j+1) then j else chooseList d a js

def chooseColor (X : Finset ℕ) (d : ℕ) (a : Assignment) : ℕ :=
  chooseList d a X.toList

def cellList (d i : ℕ) : List ℕ → Formula
  | [] => if d = i then top else bot
  | j :: js => if j = i then disj (atom (j+1)) (cellList d i js)
    else conj (neg (atom (j+1))) (cellList d i js)

def colorCell (X : Finset ℕ) (d i : ℕ) := cellList d i X.toList

theorem chooseColor_mem {X : Finset ℕ} {d : ℕ} (hd : d ∈ X) (a : Assignment) :
    chooseColor X d a ∈ X := by
  suffices aux : ∀ l : List ℕ, (∀ j ∈ l, j ∈ X) → chooseList d a l ∈ X by
    exact aux X.toList (by simp)
  intro l
  induction l with
  | nil => exact fun _ => hd
  | cons j js ih =>
    intro h
    by_cases hj : a (j+1)
    · simpa [chooseList, hj] using h j (by simp)
    · simpa [chooseList, hj] using ih (fun k hk => h k (by simp [hk]))

theorem chooseColor_pure {X : Finset ℕ} {d i : ℕ} {a : Assignment}
    (hi : i ∈ X) (h : ∀ j ∈ X, a (j+1) ↔ j = i) : chooseColor X d a = i := by
  suffices aux : ∀ l : List ℕ, i ∈ l → (∀ j ∈ l, a (j+1) ↔ j = i) → chooseList d a l = i by
    exact aux X.toList (by simp [hi]) (by simpa using h)
  intro l
  induction l with
  | nil => simp
  | cons j js ih =>
    intro hi' h'
    have hj := h' j (by simp)
    by_cases he : j = i
    · subst j
      simp [chooseList, hj.mpr rfl]
    · have hh := ih ((List.mem_cons.mp hi').resolve_left (Ne.symm he))
        (fun k hk => h' k (by simp [hk]))
      simp [chooseList, hj.not.mpr he, hh]

@[simp] theorem sat_colorCell (V : Model) (z : Point) (X : Finset ℕ) (d i : ℕ) :
    Sat V z (colorCell X d i) ↔ chooseColor X d (fun j => V j z) = i := by
  suffices aux : ∀ l : List ℕ, Sat V z (cellList d i l) ↔ chooseList d (fun j => V j z) l = i by
    exact aux X.toList
  intro l
  induction l with
  | nil => by_cases h : d = i <;> simp [cellList, chooseList, h, top, neg, Sat]
  | cons j js ih =>
    by_cases he : j = i
    · subst j
      by_cases ha : V (i+1) z <;> simp [cellList, chooseList, ha, ih]
    · by_cases ha : V (j+1) z <;> simp [cellList, chooseList, he, ha, ih]

@[simp] theorem eval_colorCell (Γ : Logic) (a : Assignment) (X : Finset ℕ) (d i : ℕ) :
    eval Γ a (colorCell X d i) ↔ chooseColor X d a = i := by
  suffices aux : ∀ l : List ℕ, eval Γ a (cellList d i l) ↔ chooseList d a l = i by
    exact aux X.toList
  intro l
  induction l with
  | nil => by_cases h : d = i <;> simp [cellList, chooseList, h, top, neg, eval]
  | cons j js ih =>
    by_cases he : j = i
    · subst j
      by_cases ha : a (i+1) <;> simp [cellList, chooseList, ha, ih]
    · by_cases ha : a (j+1) <;> simp [cellList, chooseList, he, ha, ih]

@[simp] theorem depth_colorCell (X : Finset ℕ) (d i : ℕ) : (colorCell X d i).depth = 0 := by
  suffices aux : ∀ l : List ℕ, (cellList d i l).depth = 0 by exact aux X.toList
  intro l
  induction l with
  | nil => by_cases h : d = i <;> simp [cellList, h, depth]
  | cons j js ih => by_cases h : j = i <;> simp [cellList, ih, h, depth]

end
end McKinsey
