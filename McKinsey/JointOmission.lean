module

public import McKinsey.Assignment
public import McKinsey.FiniteSyntax

/-! External validity is included in its meta-logic exactly when every finite
family of formulas outside external validity is omitted by one boxed theory. -/

@[expose] public section

namespace McKinsey
open Formula

private theorem eval_finite_box_support (A : Formula) :
    ∃ S : Finset Formula, ∀ (Γ Δ : Logic) (a : Assignment),
      (∀ B ∈ S, B ∈ Γ ↔ B ∈ Δ) → (eval Γ a A ↔ eval Δ a A) := by
  induction A with
  | atom | bot => exact ⟨∅, fun _ _ _ _ => Iff.rfl⟩
  | box A => exact ⟨{A}, fun _ _ _ h => h A (Finset.mem_singleton_self A)⟩
  | imp A B ihA ihB =>
    obtain ⟨S, hS⟩ := ihA
    obtain ⟨T, hT⟩ := ihB
    exact ⟨S ∪ T, fun Γ Δ a h =>
      imp_congr (hS Γ Δ a fun C hC => h C (Finset.mem_union_left _ hC))
        (hT Γ Δ a fun C hC => h C (Finset.mem_union_right _ hC))⟩

private theorem classical_anyOf {w : Formula → Prop} (hw : IsClassical w)
    (S : Finset Formula) (f : Formula → Formula) :
    w (anyOf S f) ↔ ∃ A ∈ S, w (f A) := by
  rw [classical_determined hw]
  exact eval_anyOf ..

/-- A finite disjunction of boxes lies in external validity exactly when its
set of bodies meets every attainable theory. -/
theorem boxed_disjunction_mem_ValM_iff (S : Finset Formula) :
    anyOf S box ∈ ValM ↔ ∀ v, IsClassical v → IsMcKinsey v → ∃ A ∈ S, A ∈ boxedTheory v := by
  constructor
  · intro h v hc hm
    exact (classical_anyOf hc S box).mp (by simpa using h v hc hm atom)
  · intro h v hc hm s
    obtain ⟨A, hA, ht⟩ := h v hc hm
    let w := fun B : Formula => v (B.subst s)
    have hw : IsClassical w := ⟨hc.1, fun _ _ => hc.2 ..⟩
    exact (classical_anyOf hw S box).mpr ⟨A, hA, (boxedTheory_normal hc hm).sub s ht⟩

/-- Every finite family outside external validity can be omitted simultaneously
iff each external validity passes the external theory's own substitution test. -/
theorem external_subset_meta_iff_joint_omission :
    ValM ⊆ metaLogic ValM ↔ ∀ S : Finset Formula, (∀ A ∈ S, A ∉ ValM) →
      ∃ v, IsClassical v ∧ IsMcKinsey v ∧ ∀ A ∈ S, A ∉ boxedTheory v := by
  classical
  constructor
  · intro inclusion S outside
    by_contra h
    have hit : ∀ v, IsClassical v → IsMcKinsey v → ∃ A ∈ S, A ∈ boxedTheory v := by
      intro v hc hm
      by_contra misses
      exact h ⟨v, hc, hm, fun A hA hmA => misses ⟨A, hA, hmA⟩⟩
    have valid := inclusion ((boxed_disjunction_mem_ValM_iff S).mpr hit)
    let a : Assignment := fun _ => False
    have root : eval ValM a (anyOf S box) := by
      simpa using valid (eval ValM a) (eval_classical ..) rfl atom
    obtain ⟨A, hS, hA⟩ := (eval_anyOf ..).mp root
    exact outside A hS hA
  · intro joint A hA v hv hΓ s
    obtain ⟨S, hS⟩ := eval_finite_box_support (A.subst s)
    let missing := S.filter fun B => B ∉ ValM
    obtain ⟨w, hc, hm, omits⟩ := joint missing fun _ h => (Finset.mem_filter.mp h).2
    have agree (B : Formula) (hB : B ∈ S) : B ∈ ValM ↔ B ∈ boxedTheory w := by
      refine ⟨fun h => (hm _).mpr (h w hc hm), ?_⟩
      intro hw
      by_contra hn
      exact omits B (Finset.mem_filter.mpr ⟨hB, hn⟩) hw
    let a := atoms v
    have truth := hA (eval (boxedTheory w) a) (eval_classical ..)
      (assignment_independence hc hm a) s
    have equal : v = eval ValM a := (classical_determined hv).trans (by rw [hΓ])
    exact equal ▸ (hS _ _ a agree).mpr truth

end McKinsey
