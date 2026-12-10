module

public import McKinsey.Core
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace McKinsey

/-! The paper's frame on an arbitrary finite set of vertex names and its realization
as a cone in the common type of natural-number-labelled points. -/

structure FrameWorld {α : Type*} (X T : Finset α) where
  Y : Finset α
  H : Finset α
  nonempty : Y.Nonempty
  vertices : Y ⊆ X
  active : H ⊆ T
  active_le : H ⊆ Y
  bit : Bool
  bit_ok : bit = true → ∃ i, Y = {i} ∧ H = {i}

namespace FrameWorld

variable {α : Type*} {X T : Finset α}

theorem ext_coords {z w : FrameWorld X T} (hY : z.Y = w.Y) (hH : z.H = w.H)
    (hb : z.bit = w.bit) : z = w := by
  cases z; cases w; congr

def sees (z w : FrameWorld X T) : Prop := w.Y ⊆ z.Y ∧ w.H ⊆ z.H

/-- The usual Kripke interpretation, with the quantifier for a box restricted
to the worlds of this particular finite frame. -/
def satisfies (V : ℕ → FrameWorld X T → Prop) (z : FrameWorld X T) : Formula → Prop
  | .atom p => V p z
  | .bot => False
  | .imp A B => satisfies V z A → satisfies V z B
  | .box A => ∀ w, sees z w → satisfies V w A

def encode (e : α ↪ ℕ) (z : FrameWorld X T) : Point where
  Y := z.Y.map e
  H := z.H.map e
  nonempty := z.nonempty.map
  active_le := Finset.map_subset_map.mpr z.active_le
  bit := z.bit
  bit_ok := by
    intro h
    obtain ⟨u, hY, hH⟩ := z.bit_ok h
    exact ⟨e u, by simp [hY], by simp [hH]⟩

def root (e : α ↪ ℕ) (hX : X.Nonempty) (hT : T ⊆ X) : Point :=
  encode e (⟨X, T, hX, fun _ h => h, fun _ h => h, hT, false, by simp⟩ : FrameWorld X T)

theorem encode_sees (e : α ↪ ℕ) (z w : FrameWorld X T) :
    Sees (encode e z) (encode e w) ↔ sees z w := by
  simp only [Sees, sees, encode, Finset.map_subset_map]

theorem root_sees (e : α ↪ ℕ) (hX : X.Nonempty) (hT : T ⊆ X) (z : FrameWorld X T) :
    Sees (root e hX hT) (encode e z) :=
  ⟨Finset.map_subset_map.mpr z.vertices, Finset.map_subset_map.mpr z.active⟩

private theorem recover_set (e : α ↪ ℕ) (S : Finset α) {s : Finset ℕ} (h : s ⊆ S.map e) :
    ∃ Y : Finset α, Y.map e = s := by
  classical
  refine ⟨S.filter (fun x => e x ∈ s), ?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hi
    exact (Finset.mem_filter.mp hx).2
  · intro hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (h hi)
    exact Finset.mem_map_of_mem _ (Finset.mem_filter.mpr ⟨hx, hi⟩)

private theorem encode_surjective_on_cone (e : α ↪ ℕ) (hX : X.Nonempty) (hT : T ⊆ X)
    (t : Point) (ht : Sees (root e hX hT) t) :
    ∃ w : FrameWorld X T, encode e w = t := by
  obtain ⟨Y, hY⟩ := recover_set e X ht.1
  obtain ⟨H, hH⟩ := recover_set e T ht.2
  have hbit : t.bit = true → ∃ i, Y = {i} ∧ H = {i} := by
    intro hb
    obtain ⟨j, h1, h2⟩ := t.bit_ok hb
    have hj : j ∈ Y.map e := by simp [hY, h1]
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    exact ⟨i, Finset.map_injective e (by simp [hY, h1]),
      Finset.map_injective e (by simp [hH, h2])⟩
  let w : FrameWorld X T :=
    ⟨Y, H, Finset.map_nonempty.mp (hY ▸ t.nonempty),
      Finset.map_subset_map.mp (hY ▸ ht.1), Finset.map_subset_map.mp (hH ▸ ht.2),
      Finset.map_subset_map.mp (by rw [hH, hY]; exact t.active_le),
      t.bit, hbit⟩
  exact ⟨w, point_ext hY hH rfl⟩

/-- Bijection onto the whole cone. Accessibility in both directions is
`encode_sees`; in particular a duplicated top retains both root copies. -/
noncomputable def coneEquiv (e : α ↪ ℕ) (hX : X.Nonempty) (hT : T ⊆ X) :
    FrameWorld X T ≃ {t : Point // Sees (root e hX hT) t} :=
  Equiv.ofBijective (fun w => ⟨encode e w, root_sees e hX hT w⟩) (by
    constructor
    · intro a b h
      have he := congrArg Subtype.val h
      exact ext_coords (Finset.map_injective e (congrArg Point.Y he))
        (Finset.map_injective e (congrArg Point.H he)) (congrArg Point.bit he)
    · rintro ⟨t, ht⟩
      obtain ⟨w, hw⟩ := encode_surjective_on_cone e hX hT t ht
      exact ⟨w, Subtype.ext hw⟩)

/-- Any finite vertex type admits the required naming by natural numbers. -/
noncomputable def vertexNames (α : Type*) [Fintype α] : α ↪ ℕ :=
  (Fintype.equivFin α).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩

theorem encode_truth (e : α ↪ ℕ) (hX : X.Nonempty) (hT : T ⊆ X) (V : Model)
    (A : Formula) (z : FrameWorld X T) :
    satisfies (fun p w => V p (encode e w)) z A ↔ Sat V (encode e z) A := by
  induction A generalizing z with
  | atom | bot => rfl
  | imp A B ihA ihB => simp only [satisfies, Sat, ihA, ihB]
  | box A ih =>
    constructor
    · intro h t ht
      obtain ⟨w, rfl⟩ := encode_surjective_on_cone e hX hT t ((root_sees e hX hT z).trans ht)
      exact (ih w).mp (h w ((encode_sees e z w).mp ht))
    · intro h w hw
      exact (ih w).mpr (h _ ((encode_sees e z w).mpr hw))

/-- A validity quantified over the common `Point` type holds for every valuation
on each finite frame F(X,T), even when its vertices use a different type. -/
theorem valid_on_frame (e : α ↪ ℕ) (hX : X.Nonempty) (hT : T ⊆ X)
    {k : Bool} (hk : k = true ∨ T = ∅) {A : Formula} (h : A ∈ theory k)
    (V : ℕ → FrameWorld X T → Prop) (z : FrameWorld X T) : satisfies V z A := by
  classical
  let j := coneEquiv e hX hT
  let W : Model := fun p t => if ht : Sees (root e hX hT) t then V p (j.symm ⟨t, ht⟩) else False
  have hW : (fun p w => W p (encode e w)) = V := by
    funext p w
    change (if ht : Sees (root e hX hT) (encode e w) then V p (j.symm ⟨_, ht⟩) else False) = V p w
    rw [dite_eq_left (root_sees e hX hT w)]
    change V p (j.symm (j w)) = _
    rw [j.symm_apply_apply]
  rw [← hW]
  apply (encode_truth e hX hT W A z).mpr
  apply h W
  rcases hk with hk | ht
  · exact Or.inl hk
  · have hH : z.H ⊆ ∅ := z.active.trans ht.le
    exact Or.inr (by simp [encode, Finset.subset_empty.mp hH])

/-- Quantifying over the global points gives exactly validity over all the
paper's frames on finite nonempty vertex types, with arbitrary atomic valuations. -/
theorem theory_iff_finite_frames (k : Bool) (A : Formula) :
    A ∈ theory k ↔ ∀ (β : Type) [Fintype β] [Nonempty β] (T : Finset β),
      (k = true ∨ T = ∅) → ∀ V (z : FrameWorld Finset.univ T), satisfies V z A := by
  classical
  constructor
  · intro h β _ _ T hk
    exact valid_on_frame (vertexNames β) Finset.univ_nonempty (Finset.subset_univ _) hk h
  · intro h V t ht
    let β := ↥t.Y
    let _ : Nonempty β := by
      obtain ⟨i, hi⟩ := t.nonempty
      exact ⟨⟨i, hi⟩⟩
    let e : β ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
    let T : Finset β := Finset.univ.filter fun i => i.val ∈ t.H
    have hY : (Finset.univ : Finset β).map e = t.Y := by
      ext i
      constructor
      · intro hi
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
        exact j.property
      · intro hi
        exact Finset.mem_map.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
    have hH : T.map e = t.H := by
      ext i
      constructor
      · intro hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
        exact (Finset.mem_filter.mp hj).2
      · intro hi
        exact Finset.mem_map.mpr ⟨⟨i, t.active_le hi⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hi⟩, rfl⟩
    have hT : T ⊆ Finset.univ := Finset.subset_univ _
    have hTop : Sees (root e Finset.univ_nonempty hT) t := ⟨hY.ge, hH.ge⟩
    obtain ⟨w, hw⟩ := encode_surjective_on_cone _ _ _ _ hTop
    have hk : k = true ∨ T = ∅ := ht.imp_right (fun h0 => by
      apply Finset.map_injective e
      simp [hH, h0])
    rw [← hw]
    exact (encode_truth _ Finset.univ_nonempty hT V A w).mp
      (h β T hk (fun p u => V p (encode e u)) w)

/-- With no active vertices the coordinate map is an isomorphism onto the
ordinary Medvedev worlds, the nonempty subsets of X under reverse inclusion. -/
def passiveEquiv (X : Finset α) :
    FrameWorld X ∅ ≃ {Y : Finset α // Y.Nonempty ∧ Y ⊆ X} where
  toFun z := ⟨z.Y, z.nonempty, z.vertices⟩
  invFun Y := ⟨Y.val, ∅, Y.property.1, Y.property.2, fun _ h => h,
    Finset.empty_subset _, false, by simp⟩
  left_inv z := by
    apply ext_coords
    · rfl
    · exact (Finset.subset_empty.mp z.active).symm
    change false = z.bit
    cases h : z.bit with
    | false => rfl
    | true =>
      obtain ⟨i, _, hi⟩ := z.bit_ok h
      have : i ∈ (∅ : Finset α) := z.active (hi ▸ Finset.mem_singleton_self i)
      exact (Finset.notMem_empty i this).elim
  right_inv _ := rfl

theorem passive_sees (z w : FrameWorld X ∅) :
    sees z w ↔ (passiveEquiv X w).val ⊆ (passiveEquiv X z).val :=
  ⟨And.left, fun h => ⟨h, fun i hi => (Finset.notMem_empty i (w.active hi)).elim⟩⟩

end FrameWorld
end McKinsey
