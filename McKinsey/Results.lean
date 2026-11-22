module

public import McKinsey.Witness
public import McKinsey.Upper

/-! The two canonical extensions, their fixed points, and the maximality
selection principle. A valuation is represented by the proposition that
each formula is true. -/
@[expose] public section

namespace McKinsey
open Formula

theorem strict_inclusion : L ⊂ Med :=
  ⟨L_subset_Med, fun h => grz_atom_not_mem_L 0 (h (grz_mem_Med (.atom 0)))⟩

/-- Theorem 1. The logic is independent of the chosen assignment. -/
theorem main_theorem :
    ∃ Γ : Logic, IsNormal Γ ∧ Γ ⊂ Med ∧
      (∀ a : Assignment, IsClassical (eval Γ a) ∧ atoms (eval Γ a) = a ∧
        boxedTheory (eval Γ a) = Γ ∧ IsMcKinsey (eval Γ a)) ∧
      ∀ p, (atom p).grz ∈ Med \ Γ :=
  ⟨L, theory_normal true, strict_inclusion, fun a =>
    ⟨eval_classical _ _, rfl, rfl, canonical_mckinsey true a⟩,
    fun p => ⟨grz_mem_Med _, grz_atom_not_mem_L p⟩⟩

/-- Fine's existence theorem with its prescribed boxed theory. -/
theorem medvedev_extension (a : Assignment) :
    IsClassical (eval Med a) ∧ IsMcKinsey (eval Med a) ∧
      atoms (eval Med a) = a ∧ boxedTheory (eval Med a) = Med :=
  ⟨eval_classical _ _, canonical_mckinsey false a, rfl, rfl⟩

def Extends (v : Formula → Prop) (a : Assignment) : Prop :=
  IsClassical v ∧ IsMcKinsey v ∧ atoms v = a

/-- Nonuniqueness at each assignment, witnessed by the very same boxed formula. -/
theorem nonuniqueness (a : Assignment) (p : ℕ) :
    ∃ u w, Extends u a ∧ Extends w a ∧ u (.box (atom p).grz) ∧
      ¬ w (.box (atom p).grz) ∧ u ≠ w := by
  have hU : eval Med a (.box (atom p).grz) := grz_mem_Med _
  have hW : ¬eval L a (.box (atom p).grz) := grz_atom_not_mem_L _
  exact ⟨eval Med a, eval L a, ⟨eval_classical .., canonical_mckinsey false a, rfl⟩,
    ⟨eval_classical .., canonical_mckinsey true a, rfl⟩, hU, hW, fun he => hW (he ▸ hU)⟩

/-- Friedman's modal Problem 42 takes every sentence letter to be true. -/
theorem friedman_problem_42 :
    ∃ u w, Extends u (fun _ => True) ∧ Extends w (fun _ => True) ∧ u ≠ w := by
  obtain ⟨u, w, hu, hw, _, _, hne⟩ := nonuniqueness (fun _ => True) 0
  exact ⟨u, w, hu, hw, hne⟩

/-- The same explicit G(H) is true in the Medvedev valuation and false in w. -/
theorem explicit_disagreement (a : Assignment) (p : ℕ) :
    ∃ r, (r = atom p ∨ r = (atom p).neg) ∧ ¬ eval L a r ∧
      eval Med a (separator r).grz ∧ ¬eval L a (separator r).grz := by
  obtain ⟨r, hlit, hr, hfalse⟩ := explicit_false_literal_instance a p
  exact ⟨r, hlit, hr, valid_eval false a (grz_mem_Med _), hfalse⟩

/-- Bevan's operator as defined using all classical valuations whose boxed
theory is the given logic. -/
def metaLogic (Γ : Logic) : Logic :=
  {A | ∀ v, IsClassical v → boxedTheory v = Γ → ∀ s, v (A.subst s)}

theorem metaLogic_fixed_of_extensions {Γ : Logic}
    (h : ∀ a, IsMcKinsey (eval Γ a)) : metaLogic Γ = Γ := by
  ext A
  constructor
  · intro hA
    let a : Assignment := fun _ => False
    exact (h a A).mpr (hA (eval Γ a) (eval_classical Γ a) rfl)
  · intro hA v hc he
    have hv : v = eval Γ (atoms v) := (classical_determined hc).trans (by rw [he])
    rw [hv]
    exact (h _ A).mp hA

/-- The original two comparable fixed points. -/
theorem fixed_points : metaLogic L = L ∧ L ⊂ Med ∧ Med = metaLogic Med :=
  ⟨metaLogic_fixed_of_extensions (canonical_mckinsey true), strict_inclusion,
    (metaLogic_fixed_of_extensions (canonical_mckinsey false)).symm⟩

def attainable (a : Assignment) : Set Logic :=
  {Γ | ∃ v, Extends v a ∧ boxedTheory v = Γ}

theorem greatest_attainable (a : Assignment) : IsGreatest (attainable a) Med := by
  refine ⟨⟨eval Med a, ⟨eval_classical .., canonical_mckinsey false a, rfl⟩, rfl⟩, ?_⟩
  rintro Γ ⟨v, hv, rfl⟩
  exact boxed_subset_med hv.1 hv.2.1

/-- Inclusion-maximality among the extensions of a fixed assignment uniquely
selects the Medvedev valuation. -/
theorem maximality_selects_med {a : Assignment} {v : Formula → Prop} (hv : Extends v a) :
    (∀ u, Extends u a → boxedTheory v ⊆ boxedTheory u → boxedTheory u ⊆ boxedTheory v) ↔
      v = eval Med a := by
  constructor
  · intro h
    have hmax := h (eval Med a) ⟨eval_classical .., canonical_mckinsey false a, rfl⟩
      (boxed_subset_med hv.1 hv.2.1)
    have he := Set.Subset.antisymm (boxed_subset_med hv.1 hv.2.1) hmax
    exact (classical_determined hv.1).trans (by rw [he, hv.2.2])
  · rintro rfl u hu _
    exact boxed_subset_med hu.1 hu.2.1

end McKinsey
