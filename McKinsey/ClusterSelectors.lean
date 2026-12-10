module

public import McKinsey.ClusterSize
public import Mathlib.Data.Fintype.Pi

/-! A propositional partition coding every endpoint color in the chosen target
cone. The selector letters start after the `m` cluster-label letters. -/

@[expose] public section
namespace McKinsey.ClusterSize
open Formula
noncomputable section
open Classical

variable {n q : ℕ} {T : Finset (Fin n)} {extra : Fin n → Fin (q + 1)}

def pickColor (r : World n q T extra) (bits : Fin n → Bool) : Fin n :=
  if h : ∃ j ∈ r.vertices, bits j = true then h.choose else r.nonempty.choose

private theorem pickColor_mem (r : World n q T extra) (bits : Fin n → Bool) :
    pickColor r bits ∈ r.vertices := by
  unfold pickColor
  split
  next h => exact h.choose_spec.1
  next => exact r.nonempty.choose_spec

def select (m : ℕ) (r : World n q T extra) (a : Assignment) : Fin n :=
  pickColor r (fun j => decide (a (m + j.val)))

theorem select_mem (m : ℕ) (r : World n q T extra) (a : Assignment) : select m r a ∈ r.vertices :=
  pickColor_mem ..

theorem select_onehot (m : ℕ) (r : World n q T extra) (a : Assignment) {i : Fin n}
    (hi : i ∈ r.vertices) (ha : ∀ j : Fin n, a (m+j.val) ↔ j = i) : select m r a = i := by
  let bits (j : Fin n) := decide (a (m+j.val))
  have he : ∃ j ∈ r.vertices, bits j = true := ⟨i, hi, decide_eq_true ((ha i).mpr rfl)⟩
  change pickColor r bits = i
  rw [pickColor, dite_eq_left he]
  exact (ha _).mp (of_decide_eq_true he.choose_spec.2)

def selectorRow (m : ℕ) (bits : Fin n → Bool) : Formula :=
  allOf Finset.univ fun j : Fin n => if bits j then atom (m+j.val) else (atom (m+j.val)).neg

def selectorCell (m : ℕ) (r : World n q T extra) (i : Fin n) : Formula :=
  anyOf (Finset.univ.filter (fun bits => pickColor r bits = i)) (selectorRow m)

private theorem row_truth {α : Type*} [LE α] (m : ℕ) (V : ℕ → α → Prop) (z : α)
    (bits : Fin n → Bool) : orderSat V z (selectorRow m bits) ↔
      bits = (fun j => decide (V (m+j.val) z)) := by
  simp only [selectorRow, ord_all, Finset.mem_univ, forall_const]
  constructor
  · intro h
    funext j
    have hj := h j
    cases hh : bits j <;> simp [hh, orderSat, neg] at hj ⊢ <;> assumption
  · rintro rfl j
    by_cases hv : V (m+j.val) z <;> simp [hv, orderSat, neg]

theorem sat_selectorCell {α : Type*} [LE α] (m : ℕ) (r : World n q T extra)
    (V : ℕ → α → Prop) (z : α) (i : Fin n) :
    orderSat V z (selectorCell m r i) ↔ select m r (fun p => V p z) = i := by
  simp only [selectorCell, ord_any, Finset.mem_filter, Finset.mem_univ, true_and, row_truth]
  constructor
  · rintro ⟨_, hi, rfl⟩
    exact hi
  · intro h
    exact ⟨_, h, rfl⟩

theorem selectorCell_onehot {α : Type*} [LE α] (m : ℕ) (r : World n q T extra)
    (V : ℕ → α → Prop) (z : α) {i : Fin n} (hi : i ∈ r.vertices)
    (hv : ∀ j : Fin n, V (m+j.val) z ↔ j=i) : orderSat V z (selectorCell m r i) :=
  (sat_selectorCell ..).mpr (select_onehot m r _ hi hv)

theorem selectorCell_depth (m : ℕ) (r : World n q T extra) (i : Fin n) :
    (selectorCell m r i).depth ≤ 0 := by
  apply depth_anyOf_le
  intro bits _
  apply depth_allOf_le
  intro j _
  split <;> simp [depth]

/-- An endpoint of the indicated color remains reachable. -/
def clusterP (m : ℕ) (r : World n q T extra) (i : Fin n) := (selectorCell m r i).box.dia

/-- All reachable endpoints have the indicated color. -/
def clusterD (m : ℕ) (r : World n q T extra) (i : Fin n) :=
  conj (clusterP m r i) (allOf (r.vertices.erase i) fun j => (clusterP m r j).neg)

/-- An active singleton carrying all `m` labels and this endpoint color is reachable. -/
def clusterQ (m : ℕ) (r : World n q T extra) (i : Fin n) :=
  (conj (clusterD m r i) (detector m)).dia

end
end McKinsey.ClusterSize
