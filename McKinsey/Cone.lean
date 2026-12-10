module

public import McKinsey.Core
public import Mathlib.Data.Finset.Prod

@[expose] public section

namespace McKinsey

noncomputable def pointOfTriple (s : Finset ℕ × Finset ℕ × Bool) : Point := by
  classical
  exact if h : s.1.Nonempty ∧ s.2.1 ⊆ s.1 ∧ (s.2.2 = true → Dup s.1 s.2.1)
    then ⟨s.1, s.2.1, h.1, h.2.1, s.2.2, h.2.2⟩ else endpoint 0

private theorem pointOfTriple_coords (z : Point) :
    pointOfTriple (z.Y, z.H, z.bit) = z := by
  have h := And.intro z.nonempty (And.intro z.active_le z.bit_ok)
  simp only [pointOfTriple, dite_eq_left h]

/-- Enumerate every point in the finite frame rooted at r, including both copies
of every duplicated active singleton. -/
noncomputable def conePoints (r : Point) : Finset Point := by
  classical
  exact ((r.Y.powerset ×ˢ (r.H.powerset ×ˢ (Finset.univ : Finset Bool))).image
    pointOfTriple).filter (Sees r)

@[simp] theorem mem_conePoints {r t : Point} : t ∈ conePoints r ↔ Sees r t := by
  classical
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨(t.Y, t.H, t.bit), ?_, pointOfTriple_coords t⟩, h⟩
    exact Finset.mk_mem_product (Finset.mem_powerset.mpr h.1)
      (Finset.mk_mem_product (Finset.mem_powerset.mpr h.2) (Finset.mem_univ _))

end McKinsey
