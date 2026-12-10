module

public import McKinsey.Core

@[expose] public section

namespace McKinsey

/-! Disjoint copies of two finite cones can be placed beneath a single fresh root.
Iterating this operation makes all invalid outer boxes fail simultaneously. -/

private def relabel (f : ℕ → ℕ) (s : Point) : Point where
  Y := s.Y.image f
  H := s.H.image f
  nonempty := s.nonempty.image f
  active_le := Finset.image_subset_image s.active_le
  bit := s.bit
  bit_ok := by
    intro h
    obtain ⟨u, hY, hH⟩ := s.bit_ok h
    exact ⟨f u, by simp [hY], by simp [hH]⟩

private theorem relabel_mono (f : ℕ → ℕ) {s t : Point} (h : Sees s t) :
    Sees (relabel f s) (relabel f t) :=
  ⟨Finset.image_subset_image h.1, Finset.image_subset_image h.2⟩

private theorem image_twice {f g : ℕ → ℕ} {s : Finset ℕ}
    (h : ∀ i ∈ s, g (f i) = i) : (s.image f).image g = s := by
  rw [Finset.image_image]
  calc
    _ = s.image id := Finset.image_congr h
    _ = _ := Finset.image_id

private theorem relabel_twice {f g : ℕ → ℕ} {s : Point}
    (h : ∀ i ∈ s.Y, g (f i) = i) : relabel g (relabel f s) = s := by
  apply point_ext
  · exact image_twice h
  · exact image_twice (fun i hi => h i (s.active_le hi))
  · rfl

private theorem relabel_back (f g : ℕ → ℕ) (hgf : Function.LeftInverse g f)
    {s t : Point} (h : Sees (relabel f s) t) :
    ∃ u, Sees s u ∧ relabel f u = t := by
  refine ⟨relabel g t, ?_, relabel_twice ?_⟩
  · have back := relabel_mono g h
    rwa [relabel_twice (fun i _ => hgf i)] at back
  · intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (h.1 hj)
    rw [hgf]

private theorem relabel_truth (f g : ℕ → ℕ) (hgf : Function.LeftInverse g f)
    (V W : Model) (hAtom : ∀ p s, W p (relabel f s) ↔ V p s) (A : Formula) (s : Point) :
    Sat W (relabel f s) A ↔ Sat V s A := by
  induction A generalizing s with
  | atom p => exact hAtom p s
  | bot => rfl
  | imp A B ihA ihB => simp only [Sat, ihA, ihB]
  | box A ih =>
    constructor
    · intro h t ht
      exact (ih t).mp (h (relabel f t) (relabel_mono f ht))
    · intro h t ht
      obtain ⟨u, hu, rfl⟩ := relabel_back f g hgf ht
      exact (ih u).mpr (h u hu)

/-- Odd and positive even vertex names reserve zero for the fresh root. -/
private def leftName (n : ℕ) := 2 * n + 1
private def rightName (n : ℕ) := 2 * n + 2
private def original (n : ℕ) := (n - 1) / 2

private theorem left_inverse : Function.LeftInverse original leftName := by
  intro n
  simp [original, leftName]
private theorem right_inverse : Function.LeftInverse original rightName := by
  intro n
  unfold original rightName
  omega

private def jointRoot (l r : Point) : Point where
  Y := insert 0 ((l.Y.image leftName) ∪ (r.Y.image rightName))
  H := (l.H.image leftName) ∪ (r.H.image rightName)
  nonempty := Finset.insert_nonempty _ _
  active_le := by
    intro i hi
    apply Finset.mem_insert_of_mem
    exact Finset.union_subset_union (Finset.image_subset_image l.active_le)
      (Finset.image_subset_image r.active_le) hi
  bit := false
  bit_ok := by simp

private theorem joint_left (l r : Point) : Sees (jointRoot l r) (relabel leftName l) := by
  exact ⟨fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h),
    fun _ h => Finset.mem_union_left _ h⟩

private theorem joint_right (l r : Point) : Sees (jointRoot l r) (relabel rightName r) := by
  exact ⟨fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_right _ h),
    fun _ h => Finset.mem_union_right _ h⟩

private theorem joint_allowed {k : Bool} {l r : Point} (hl : Allowed k l) (hr : Allowed k r) :
    Allowed k (jointRoot l r) := by
  rcases hl with hk | hl
  · exact Or.inl hk
  rcases hr with hk | hr
  · exact Or.inl hk
  exact Or.inr (by simp [jointRoot, hl, hr])

private noncomputable def jointModel (V W : Model) (a : Assignment) : Model := by
  classical
  exact fun p s => if 0 ∈ s.Y then a p else
    if ∃ i ∈ s.Y, i % 2 = 1 then V p (relabel original s) else W p (relabel original s)

private theorem joint_atoms (V W : Model) (a : Assignment) (l r : Point) (p : ℕ) :
    jointModel V W a p (jointRoot l r) ↔ a p := by simp [jointModel, jointRoot]

private theorem jointModel_left (V W : Model) (a : Assignment) (p : ℕ) (s : Point) :
    jointModel V W a p (relabel leftName s) ↔ V p s := by
  classical
  have h0 : 0 ∉ (relabel leftName s).Y := by simp [relabel, leftName]
  obtain ⟨u, hu⟩ := s.nonempty
  have h1 : ∃ i ∈ (relabel leftName s).Y, i % 2 = 1 :=
    ⟨leftName u, Finset.mem_image_of_mem _ hu, by unfold leftName; omega⟩
  simp [jointModel, h0, h1, relabel_twice (fun i _ => left_inverse i)]

private theorem jointModel_right (V W : Model) (a : Assignment) (p : ℕ) (s : Point) :
    jointModel V W a p (relabel rightName s) ↔ W p s := by
  classical
  have h0 : 0 ∉ (relabel rightName s).Y := by simp [relabel, rightName]
  have h1 : ¬∃ i ∈ (relabel rightName s).Y, i % 2 = 1 := by
    rintro ⟨_, hi, h⟩
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
    unfold rightName at h
    omega
  simp [jointModel, h0, h1, relabel_twice (fun i _ => right_inverse i)]

private theorem realize_boxes (k : Bool) (a : Assignment) (bs : List Formula) :
    ∃ (V : Model) (s : Point), Allowed k s ∧ (∀ p, V p s ↔ a p) ∧
      ∀ B ∈ bs, B ∉ theory k → ∃ t, Sees s t ∧ ¬ Sat V t B := by
  classical
  induction bs with
  | nil =>
    exact ⟨fun p _ => a p, endpoint 0, Or.inr rfl, fun _ => Iff.rfl, by simp⟩
  | cons B bs ih =>
    obtain ⟨V, l, hl, hAtoms, hFails⟩ := ih
    by_cases hB : B ∈ theory k
    · refine ⟨V, l, hl, hAtoms, ?_⟩
      intro C hC hc
      rcases List.mem_cons.mp hC with rfl | hC
      · exact (hc hB).elim
      · exact hFails _ hC hc
    · change ¬ ∀ W r, Allowed k r → Sat W r B at hB
      push Not at hB
      obtain ⟨W, r, hr, hBad⟩ := hB
      refine ⟨jointModel V W a, jointRoot l r, joint_allowed hl hr, joint_atoms _ _ _ _ _, ?_⟩
      intro C hC hc
      rcases List.mem_cons.mp hC with rfl | hC
      · exact ⟨relabel rightName r, joint_right l r,
          fun h => hBad ((relabel_truth _ _ right_inverse _ _ (jointModel_right V W a) _ _).mp h)⟩
      · obtain ⟨t, ht, hBad'⟩ := hFails C hC hc
        exact ⟨relabel leftName t, (joint_left l r).trans (relabel_mono _ ht),
          fun h => hBad' ((relabel_truth _ _ left_inverse _ _ (jointModel_left V W a) _ _).mp h)⟩

private def outerBoxes : Formula → List Formula
  | .atom _ | .bot => []
  | .imp A B => outerBoxes A ++ outerBoxes B
  | .box A => [A]

private theorem outer_agreement {k : Bool} {V : Model} {s : Point} {a : Assignment}
    (ha : ∀ p, V p s ↔ a p) (E : Formula)
    (hb : ∀ B ∈ outerBoxes E, Sat V s (.box B) ↔ B ∈ theory k) :
    Sat V s E ↔ eval (theory k) a E := by
  induction E with
  | atom p => exact ha p
  | bot => rfl
  | imp A B ihA ihB =>
    exact imp_congr (ihA (fun C hc => hb C (List.mem_append_left _ hc)))
      (ihB (fun C hc => hb C (List.mem_append_right _ hc)))
  | box A => exact hb A (by simp [outerBoxes])

/-- Lemma 2. Every frame-valid formula is true under the associated canonical valuation.
The passive case gives the same result for ordinary Medvedev frames. -/
theorem valid_eval (k : Bool) (a : Assignment) {E : Formula} (h : E ∈ theory k) :
    eval (theory k) a E := by
  classical
  obtain ⟨V, s, hs, ha, hn⟩ := realize_boxes k a (outerBoxes E)
  refine (outer_agreement ha E ?_).mp (h V s hs)
  intro B hB
  constructor
  · intro hb
    by_contra hnB
    obtain ⟨t, ht, hFalse⟩ := hn B hB hnB
    exact hFalse (hb t ht)
  · exact fun hB t ht => hB V t (hs.mono ht)

end McKinsey
