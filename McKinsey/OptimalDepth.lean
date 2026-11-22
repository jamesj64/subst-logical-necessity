module

public import McKinsey.Witness
public import McKinsey.Presentation
public import McKinsey.Subset
public import McKinsey.Upper
public import McKinsey.SyntaxSupport
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi

/-! A true possibility with no depth-two witnessing substitution. -/

@[expose] public section

namespace McKinsey
open Formula

/-- Depth-zero formulas see only their own letters at the current world. -/
private theorem row_agreement {α β : Type*} {X T : Finset α}
    (S : SubsetSemantics β) (u : β) (V : ℕ → FrameWorld X T → Prop) (w : FrameWorld X T)
    (A : Formula) (hd : A.depth = 0) (rows : ∀ p ∈ A.letters, V p w ↔ S.holds u (atom p)) :
    FrameWorld.satisfies V w A ↔ S.holds u A := by
  induction A with
  | atom p => exact rows p (Finset.mem_singleton_self _)
  | bot => exact (iff_false_intro (S.boolean u).1).symm
  | imp A B ihA ihB =>
    simp only [depth, Nat.max_eq_zero_iff] at hd
    exact (imp_congr (ihA hd.1 (fun p hp => rows p (Finset.mem_union_left _ hp)))
      (ihB hd.2 (fun p hp => rows p (Finset.mem_union_right _ hp)))).trans ((S.boolean u).2 ..).symm
  | box A _ => simp [depth] at hd

/-- Each distinct accessible row on the finitely many letters of A gets
a singleton in a finite passive frame. An extra vertex reserves its root.
Thus Med's depth-one formulas hold in every reflexive model, even infinite ones. -/
theorem depth_one_med_reflexive {α : Type*} (S : SubsetSemantics α) (z : α)
    (refl : S.rel z z) {A : Formula} (hd : A.depth ≤ 1) (h : A ∈ Med) : S.holds z A := by
  classical
  let profile (u : α) (p : ↥A.letters) : Bool := decide (S.holds u (atom p.val))
  let β := Option (↥A.letters → Bool)
  let W := FrameWorld (Finset.univ : Finset β) (∅ : Finset β)
  let root : W := ⟨Finset.univ, ∅, Finset.univ_nonempty, fun _ h => h, fun _ h => h,
    Finset.empty_subset _, false, by simp⟩
  let f (w : W) : α :=
    if ex : ∃ u, S.rel z u ∧ w.Y = {some (profile u)} then ex.choose else z
  let V (p : ℕ) (w : W) := S.holds (f w) (atom p)
  have rootImage : f root = z := by
    apply dite_eq_right
    rintro ⟨u, _, he⟩
    have hnone : (none : β) ∈ root.Y := Finset.mem_univ _
    simp [he] at hnone
  have forth (t : W) : S.rel z (f t) := by
    unfold f
    split
    next ex => exact ex.choose_spec.1
    next => exact refl
  have back (u : α) (hu : S.rel z u) : ∃ t : W, FrameWorld.sees root t ∧
      ∀ p ∈ A.letters, V p t ↔ S.holds u (atom p) := by
    let t : W := ⟨{some (profile u)}, ∅, by simp, Finset.subset_univ _, fun _ h => h,
      Finset.empty_subset _, false, by simp⟩
    have ex : ∃ v, S.rel z v ∧ t.Y = {some (profile v)} := ⟨u, hu, rfl⟩
    have eq := Option.some.inj (Finset.singleton_inj.mp ex.choose_spec.2)
    refine ⟨t, ⟨Finset.subset_univ _, fun _ h => h⟩, fun p hp => ?_⟩
    have hh := congrFun eq (⟨p,hp⟩ : ↥A.letters)
    change S.holds (f t) (atom p) ↔ S.holds u (atom p)
    rw [show f t = ex.choose from dite_eq_left ex]
    simpa [profile] using hh.symm
  have transfer (C : Formula) (hletters : C.letters ⊆ A.letters) (hdepth : C.depth ≤ 1) :
      FrameWorld.satisfies V root C ↔ S.holds z C := by
    induction C with
    | atom p => exact rootImage ▸ Iff.rfl
    | bot => exact (iff_false_intro (S.boolean z).1).symm
    | imp B C ihB ihC =>
      exact (imp_congr
        (ihB (fun _ hp => hletters (Finset.mem_union_left _ hp)) ((Nat.le_max_left ..).trans hdepth))
        (ihC (fun _ hp => hletters (Finset.mem_union_right _ hp)) ((Nat.le_max_right ..).trans hdepth))).trans
        ((S.boolean z).2 ..).symm
    | box C _ =>
      have zero : C.depth = 0 := by simpa [depth] using hdepth
      rw [S.box_iff]
      constructor
      · intro hall u hu
        obtain ⟨t, ht, he⟩ := back u hu
        exact (row_agreement S u V t C zero (fun p hp => he p (hletters hp))).mp (hall t ht)
      · intro hall t _
        exact (row_agreement S (f t) V t C zero (fun _ _ => Iff.rfl)).mpr (hall _ (forth t))
  exact (transfer A (fun _ hp => hp) hd).mp
    ((FrameWorld.theory_iff_finite_frames false A).mp h β ∅ (Or.inr rfl) _ root)

/-- Every admissible boxed theory agrees with Med up to depth one. -/
theorem depth_one_boxed_iff_med {v : Formula → Prop} (hc : IsClassical v) (hm : IsMcKinsey v)
    (A : Formula) (hd : A.depth ≤ 1) : A ∈ boxedTheory v ↔ A ∈ Med := by
  refine ⟨fun h => boxed_subset_med hc hm h, fun h => (hm A).mpr fun s => ?_⟩
  exact depth_one_med_reflexive (substitutionSemantics v hc hm) s
    ⟨atom, funext fun p => ((s p).subst_id).symm⟩ hd h

theorem depth_one_mem_iff_med (A : Formula) (hd : A.depth ≤ 1) : A ∈ L ↔ A ∈ Med :=
  depth_one_boxed_iff_med (eval_classical L (fun _ => False)) (canonical_mckinsey true _) A hd

/-- Every McKinsey interpretation agrees with Med at its assignment up to depth two. -/
theorem depth_two_mckinsey_iff_med {v : Formula → Prop} (hc : IsClassical v) (hm : IsMcKinsey v)
    (A : Formula) (hd : A.depth ≤ 2) : v A ↔ eval Med (atoms v) A := by
  induction A with
  | atom => rfl
  | bot => exact iff_false_intro hc.1
  | imp A B ihA ihB =>
    exact (hc.2 ..).trans (imp_congr (ihA ((Nat.le_max_left ..).trans hd))
      (ihB ((Nat.le_max_right ..).trans hd)))
  | box A _ => exact depth_one_boxed_iff_med hc hm A (Nat.le_of_succ_le_succ hd)

theorem depth_two_eval_iff_med (a : Assignment) (A : Formula) (hd : A.depth ≤ 2) :
    eval L a A ↔ eval Med a A :=
  depth_two_mckinsey_iff_med (eval_classical L a) (canonical_mckinsey true _) A hd

/-- If G(S) failed, its boxed antecedent would also hold in Med's
interpretation, where G(S) forces S. Depth-two agreement transfers S back. -/
theorem mckinsey_grz_of_depth_two {v : Formula → Prop} (hc : IsClassical v) (hm : IsMcKinsey v)
    (S : Formula) (hd : S.depth ≤ 2) : v S.grz := by
  apply (hc.2 ..).mpr
  intro hθ
  exact (depth_two_mckinsey_iff_med hc hm S hd).mpr
    ((valid_eval false (atoms v) (grz_mem_Med S)) (boxed_subset_med hc hm hθ))

theorem eval_grz_of_depth_two (a : Assignment) (S : Formula) (hd : S.depth ≤ 2) :
    eval L a S.grz :=
  mckinsey_grz_of_depth_two (eval_classical L a) (canonical_mckinsey true _) S hd

/-- Every McKinsey valuation omitting the necessity of G(p) refutes the
universal depth-two witness conjecture. -/
theorem no_depth_two_witness_of_omits_grz {v : Formula → Prop} (hc : IsClassical v) (hm : IsMcKinsey v)
    (p : ℕ) (omits : ¬v (atom p).grz.box) : v (atom p).grz.neg.dia ∧
    ∀ s : ℕ → Formula, (s p).depth ≤ 2 → ¬v ((atom p).grz.neg.subst s) := by
  classical
  refine ⟨(hc.2 ..).mpr (fun hb => (omits ((hm _).mpr (fun s => ?_))).elim), ?_⟩
  · by_contra h
    have hnn := (hm _).mp hb s
    exact hc.1 ((hc.2 ..).mp hnn ((hc.2 ..).mpr (fun hG => (h hG).elim)))
  · intro s hd hn
    exact hc.1 ((hc.2 ..).mp hn (mckinsey_grz_of_depth_two hc hm (s p) hd))

theorem no_depth_two_witness (a : Assignment) (p : ℕ) :
    eval L a (atom p).grz.neg.dia ∧
    ∀ s : ℕ → Formula, (s p).depth ≤ 2 → ¬ eval L a ((atom p).grz.neg.subst s) :=
  no_depth_two_witness_of_omits_grz (eval_classical L a) (canonical_mckinsey true _) p
    (grz_atom_not_mem_L p)

end McKinsey
