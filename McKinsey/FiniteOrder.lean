module

public import McKinsey.Core
public import Mathlib.Order.Preorder.Finite

@[expose] public section

namespace McKinsey

/-- Standard Kripke semantics when the accessibility relation is an order. -/
def orderSat {α : Type*} [LE α] (V : ℕ → α → Prop) (z : α) : Formula → Prop
  | .atom p => V p z
  | .bot => False
  | .imp A B => orderSat V z A → orderSat V z B
  | .box A => ∀ y, z ≤ y → orderSat V y A

/-- Section 2. Every finite partial order validates the Grzegorczyk axiom,
even when an arbitrary modal formula stands in place of its variable. -/
theorem finite_order_validates_grz {α : Type*} [PartialOrder α] [Finite α]
    (V : ℕ → α → Prop) (z : α) (A : Formula) : orderSat V z A.grz := by
  classical
  intro antecedent
  by_contra hn
  let s : Set α := {y | z ≤ y ∧ ¬orderSat V y A}
  obtain ⟨y, hy⟩ := (Set.toFinite s).exists_maximal (show s.Nonempty from ⟨z, le_rfl, hn⟩)
  obtain ⟨hzy, hny⟩ := hy.1
  apply hny (antecedent y hzy ?_)
  intro t hyt ht u htu
  by_contra hnu
  have hyu := hyt.trans htu
  have huy := hy.2 (show u ∈ s from ⟨hzy.trans hyu, hnu⟩) hyu
  have hty : t = y := le_antisymm (htu.trans huy) hyt
  exact hny (hty ▸ ht)

end McKinsey
