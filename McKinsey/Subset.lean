module

public import McKinsey.Rows
public import McKinsey.Detector

/-! The Bacon–Fine subset schema, its direct frame proof, and the logic of the
full substitution class. Both validity arguments use the same induction on
nonempty sets of reachable endpoint colors. -/
@[expose] public section

namespace McKinsey
open Formula
noncomputable section
open Classical

def properParts (Y : Finset ℕ) : Finset (Finset ℕ) :=
  Y.powerset.filter fun Z => Z.Nonempty ∧ Z ≠ Y

@[simp] theorem mem_properParts {Y Z : Finset ℕ} :
    Z ∈ properParts Y ↔ Z.Nonempty ∧ Z ⊂ Y := by
  simp only [properParts, Finset.mem_filter, Finset.mem_powerset]
  rw [Finset.ssubset_iff_subset_ne]
  tauto

/-- Base clause: an endpoint of color i is accessible exactly for the one
color in Y. This form also assigns an unused value to the empty index. -/
def subsetBase (X : Finset ℕ) (A : ℕ → Formula) (Y : Finset ℕ) : Formula :=
  conj (allOf Y (fun i => (A i).box.dia))
    (allOf (X \ Y) (fun i => (A i).box.dia.neg))

def subsetStep (Y : Finset ℕ) (d : Finset ℕ → Formula) : Formula :=
  let all := allOf (properParts Y) (fun Z => (d Z).dia)
  conj all (box (disj all (anyOf (properParts Y) d)))

def subsetD (X : Finset ℕ) (A : ℕ → Formula) (Y : Finset ℕ) : Formula :=
  if Y.card ≤ 1 then subsetBase X A Y else
    subsetStep Y (fun Z => if _h : Z ⊂ Y then subsetD X A Z else bot)
termination_by Y.card
decreasing_by exact Finset.card_lt_card _h

def subsetPrinciple (X : Finset ℕ) (A : ℕ → Formula) : Formula :=
  anyOf (X.powerset.filter Finset.Nonempty) (subsetD X A)

structure SubsetSemantics (W : Type*) where
  holds : W → Formula → Prop
  boolean (w : W) : IsClassical (holds w)
  rel : W → W → Prop
  box_iff (w : W) (B : Formula) : holds w B.box ↔ ∀ t, rel w t → holds t B

namespace SubsetSemantics
variable {W : Type*} (S : SubsetSemantics W)

private theorem conj_iff (w : W) (B C : Formula) :
    S.holds w (conj B C) ↔ S.holds w B ∧ S.holds w C := by
  rw [classical_determined (S.boolean w)]
  exact eval_conj .. 

private theorem disj_iff (w : W) (B C : Formula) :
    S.holds w (disj B C) ↔ S.holds w B ∨ S.holds w C := by
  rw [classical_determined (S.boolean w)]
  exact eval_disj ..

private theorem neg_iff (w : W) (B : Formula) :
    S.holds w B.neg ↔ ¬ S.holds w B := by
  simp [neg, (S.boolean w).2, (S.boolean w).1]

private theorem all_iff {α : Type*} (w : W) (X : Finset α) (B : α → Formula) :
    S.holds w (allOf X B) ↔ ∀ i ∈ X, S.holds w (B i) := by
  rw [classical_determined (S.boolean w)]
  exact eval_allOf ..

private theorem any_iff {α : Type*} (w : W) (X : Finset α) (B : α → Formula) :
    S.holds w (anyOf X B) ↔ ∃ i ∈ X, S.holds w (B i) := by
  rw [classical_determined (S.boolean w)]
  exact eval_anyOf ..

private theorem dia_iff (w : W) (B : Formula) :
    S.holds w B.dia ↔ ∃ t, S.rel w t ∧ S.holds t B := by
  simp [dia, S.neg_iff, S.box_iff]

/-- The recursive description holds wherever the nonempty projection equals its
index, provided every nonempty subset can be realized by a successor. -/
private theorem at_image {X : Finset ℕ} {A : ℕ → Formula} (g : W → Finset ℕ)
    (g_ne : ∀ w, (g w).Nonempty) (g_le : ∀ w, g w ⊆ X)
    (g_cell : ∀ w i, i ∈ X → (S.holds w (A i).box.dia ↔ i ∈ g w))
    (forth : ∀ w t, S.rel w t → g t ⊆ g w)
    (back : ∀ w Z, Z.Nonempty → Z ⊆ g w → ∃ t, S.rel w t ∧ g t = Z)
    (Y : Finset ℕ) (w : W) (hw : g w = Y) : S.holds w (subsetD X A Y) := by
  induction Y using Finset.strongInduction generalizing w with
  | H Y ih =>
    rw [subsetD]
    split
    · simp only [subsetBase, S.conj_iff, S.all_iff, S.neg_iff]
      constructor
      · intro i hi
        rw [← hw] at hi
        exact (g_cell _ _ (g_le _ hi)).mpr hi
      · intro i hi hp
        obtain ⟨hiX, hnot⟩ := Finset.mem_sdiff.mp hi
        exact hnot (hw ▸ (g_cell _ _ hiX).mp hp)
    · let d (Z : Finset ℕ) := if Z ⊂ Y then subsetD X A Z else bot
      have hd (Z : Finset ℕ) (hz : Z ⊂ Y) : d Z = subsetD X A Z := by simp [d, hz]
      have reach (t : W) (ht : g t = Y) :
          S.holds t (allOf (properParts Y) (fun Z => (d Z).dia)) := by
        apply (S.all_iff ..).mpr
        intro Z hZ
        obtain ⟨hne, hlt⟩ := mem_properParts.mp hZ
        obtain ⟨u, htu, hu⟩ := back t Z hne (ht ▸ hlt.le)
        rw [hd Z hlt, S.dia_iff]
        exact ⟨u, htu, ih Z hlt u hu⟩
      change S.holds w (subsetStep Y d)
      rw [subsetStep, S.conj_iff, S.box_iff]
      refine ⟨reach w hw, fun t ht => (S.disj_iff ..).mpr ?_⟩
      by_cases eq : g t = Y
      · exact Or.inl (reach t eq)
      · have hlt : g t ⊂ Y := Finset.ssubset_iff_subset_ne.mpr ⟨hw ▸ forth w t ht, eq⟩
        refine Or.inr ((S.any_iff ..).mpr ⟨g t, mem_properParts.mpr ⟨g_ne t, hlt⟩, ?_⟩)
        rw [hd _ hlt]
        exact ih _ hlt t rfl

theorem subset_principle {X : Finset ℕ} {A : ℕ → Formula} (g : W → Finset ℕ)
    (g_ne : ∀ w, (g w).Nonempty) (g_le : ∀ w, g w ⊆ X)
    (g_cell : ∀ w i, i ∈ X → (S.holds w (A i).box.dia ↔ i ∈ g w))
    (forth : ∀ w t, S.rel w t → g t ⊆ g w)
    (back : ∀ w Z, Z.Nonempty → Z ⊆ g w → ∃ t, S.rel w t ∧ g t = Z)
    (w : W) : S.holds w (subsetPrinciple X A) :=
  (S.any_iff ..).mpr ⟨g w, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (g_le w), g_ne w⟩,
    S.at_image g g_ne g_le g_cell forth back _ _ rfl⟩

end SubsetSemantics

/-- The external logic quantifies over every uniform substitution at every
classical valuation satisfying McKinsey's biconditional. -/
def ValM : Logic := {B | ∀ v, IsClassical v → IsMcKinsey v → ∀ s, v (B.subst s)}

def substitutionSemantics (v : Formula → Prop) (hc : IsClassical v) (hm : IsMcKinsey v) :
    SubsetSemantics (ℕ → Formula) where
  holds s B := v (B.subst s)
  boolean _ := ⟨hc.1, fun _ _ => hc.2 ..⟩
  rel s t := ∃ k, t = fun p => (s p).subst k
  box_iff s B := by
    change v (B.subst s).box ↔ _
    rw [hm]
    constructor
    · rintro h _ ⟨k, rfl⟩
      simpa only [subst_comp] using h k
    · intro h k
      simpa only [subst_comp] using h _ ⟨k, rfl⟩

theorem subsetPrinciple_mem_ValM {X : Finset ℕ} {A : ℕ → Formula} (hP : RowPartition X A) :
    subsetPrinciple X A ∈ ValM := by
  intro v hc hm s
  let S := substitutionSemantics v hc hm
  apply S.subset_principle (rowImage X A) (rowImage_nonempty hP)
  · exact fun _ _ hi => (mem_rowImage.mp hi).1
  · intro t i hi
    change v (((A i).subst t).box.dia) ↔ _
    simp [diaBox_iff_row hc hm, hi]
  · rintro t _ ⟨k, rfl⟩
    exact rowImage_mono X A t k
  · intro t Z hn hz
    obtain ⟨k, hk⟩ := rowImage_back hP t hn hz
    exact ⟨_, ⟨k, rfl⟩, hk⟩

private theorem sees_endpoint {z : Point} {i : ℕ} (hi : i ∈ z.Y) : Sees z (endpoint i) :=
  ⟨Finset.singleton_subset_iff.mpr hi, Finset.empty_subset _⟩

private theorem sat_endpoint_row (V : Model) (u : ℕ) (B : Formula) :
    Sat V (endpoint u) B ↔ row (fun i => V i (endpoint u)) B := by
  induction B with
  | atom | bot => rfl
  | imp B C hB hC => simp only [sat_imp, row, hB, hC]
  | box B hB =>
    exact ⟨fun h => hB.mp (h _ (Sees.refl _)), fun h t ht => endpoint_only ht ▸ hB.mpr h⟩

/-- Direct frame proof. The projection colors each reachable endpoint by its
unique partition cell. A nonempty subset of colors is realized by retaining
precisely the vertices with a selected color and deactivating them. -/
theorem subsetPrinciple_mem_L {X : Finset ℕ} {A : ℕ → Formula} (hP : RowPartition X A) :
    subsetPrinciple X A ∈ L := by
  intro V z _
  let S : SubsetSemantics Point :=
    ⟨Sat V, fun _ => ⟨id, fun _ _ => Iff.rfl⟩, Sees, fun _ _ => Iff.rfl⟩
  let c (u : ℕ) := (hP (fun i => V i (endpoint u))).exists.choose
  have hc (u : ℕ) : c u ∈ X ∧ row (fun i => V i (endpoint u)) (A (c u)) :=
    (hP _).exists.choose_spec
  have hcell (u i : ℕ) (hi : i ∈ X) : Sat V (endpoint u) (A i) ↔ c u = i := by
    rw [sat_endpoint_row]
    exact ⟨fun h => (hP _).unique (hc u) ⟨hi, h⟩, fun h => h ▸ (hc u).2⟩
  apply S.subset_principle (fun w => w.Y.image c) (fun w => w.nonempty.image c)
  · intro w i hi
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
    exact (hc u).1
  · intro w i hi
    change Sat _ _ _ ↔ _
    rw [sat_dia]
    constructor
    · rintro ⟨t, hwt, ht⟩
      obtain ⟨u, hu⟩ := t.nonempty
      exact Finset.mem_image.mpr ⟨u, hwt.1 hu, (hcell u i hi).mp (ht _ (sees_endpoint hu))⟩
    · intro h
      obtain ⟨u, hu, he⟩ := Finset.mem_image.mp h
      refine ⟨endpoint u, sees_endpoint hu, fun t ht => ?_⟩
      rw [endpoint_only ht]
      exact (hcell _ _ hi).mpr he
  · exact fun _ _ ht => Finset.image_subset_image ht.1
  · intro w Z hn hz
    let Y := w.Y.filter (fun u => c u ∈ Z)
    have im : Y.image c = Z := by
      ext i
      constructor
      · intro hi
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
        exact (Finset.mem_filter.mp hu).2
      · intro hi
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (hz hi)
        exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hi⟩, rfl⟩
    have ne : Y.Nonempty := by
      obtain ⟨i, hi⟩ := hn
      obtain ⟨u, hu, _⟩ := Finset.mem_image.mp (im ▸ hi)
      exact ⟨u, hu⟩
    exact ⟨⟨Y, ∅, ne, Finset.empty_subset _, false, by simp⟩,
      ⟨Finset.filter_subset _ _, Finset.empty_subset _⟩, im⟩

/-- All boxes and diamonds agree at mutually accessible points. In particular
each recursively generated subset description is constant on a cluster. -/
theorem subsetD_cluster {X Y : Finset ℕ} {A : ℕ → Formula} {V : Model} {z t : Point}
    (hzt : Sees z t) (htz : Sees t z) :
    Sat V z (subsetD X A Y) ↔ Sat V t (subsetD X A Y) := by
  have hb (B : Formula) : Sat V z B.box ↔ Sat V t B.box :=
    ⟨fun h u hu => h u (hzt.trans hu), fun h u hu => h u (htz.trans hu)⟩
  have hd (B : Formula) : Sat V z B.dia ↔ Sat V t B.dia := by
    simp only [dia, sat_neg, hb]
  rw [subsetD]
  split
  · simp only [subsetBase, sat_conj, sat_allOf, sat_neg, hd]
  · simp only [subsetStep, sat_conj, sat_allOf, hb, hd]


end
end McKinsey
