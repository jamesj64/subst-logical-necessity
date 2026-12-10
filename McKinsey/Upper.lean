module

public import McKinsey.Rows
public import McKinsey.Partition

/-! Bacon and Fine's upper bound. The Boolean row image is the bounded morphism
from worlds of substitutions to the Medvedev frame. Its fibers are definable, so
an arbitrary valuation on that finite target can be transferred by substitution. -/
@[expose] public section

namespace McKinsey
open Formula
noncomputable section
open Classical

private def atSub (v : Formula → Prop) (s : ℕ → Formula) (B : Formula) :=
  v (B.subst s)

private theorem atSub_classical {v : Formula → Prop} (hc : IsClassical v) (s : ℕ → Formula) :
    IsClassical (atSub v s) := ⟨hc.1, fun _ _ => hc.2 _ _⟩

private theorem atSub_all {v : Formula → Prop} (hc : IsClassical v) (s : ℕ → Formula)
    (X : Finset α) (F : α → Formula) :
    atSub v s (allOf X F) ↔ ∀ i ∈ X, atSub v s (F i) := by
  rw [classical_determined (atSub_classical hc s)]
  exact eval_allOf _ _ _ _

private theorem atSub_any {v : Formula → Prop} (hc : IsClassical v) (s : ℕ → Formula)
    (X : Finset α) (F : α → Formula) :
    atSub v s (anyOf X F) ↔ ∃ i ∈ X, atSub v s (F i) := by
  rw [classical_determined (atSub_classical hc s)]
  exact eval_anyOf _ _ _ _

private def rowFiber (X : Finset ℕ) (A : ℕ → Formula) (Y : Finset ℕ) :=
  allOf X (fun i => if i ∈ Y then (A i).box.dia else (A i).box.dia.neg)

private theorem atSub_fiber {v : Formula → Prop} (hc : IsClassical v) (hm : IsMcKinsey v)
    (s : ℕ → Formula) {X Y : Finset ℕ} (hY : Y ⊆ X) (A : ℕ → Formula) :
    atSub v s (rowFiber X A Y) ↔ rowImage X A s = Y := by
  unfold rowFiber
  rw [atSub_all hc]
  have cell (i) (hi : i ∈ X) : atSub v s (A i).box.dia ↔ i ∈ rowImage X A s := by
    change v ((A i).subst s).box.dia ↔ _
    simp [diaBox_iff_row hc hm, hi]
  have negCell (i) (hi : i ∈ X) : atSub v s (A i).box.dia.neg ↔ i ∉ rowImage X A s := by
    change v (.imp (((A i).box.dia).subst s) .bot) ↔ _
    rw [hc.2]
    exact (imp_congr (cell i hi) (iff_false_intro hc.1))
  constructor
  · intro h
    ext i
    by_cases hi : i ∈ X
    · specialize h i hi
      by_cases hiy : i ∈ Y
      · simp only [hiy, ↓reduceIte] at h
        exact ⟨fun _ => hiy, fun _ => (cell i hi).mp h⟩
      · simp only [hiy, ↓reduceIte] at h
        exact ⟨fun hmem => False.elim ((negCell i hi).mp h hmem),
          fun hmem => False.elim (hiy hmem)⟩
    · exact ⟨fun h => False.elim (hi (mem_rowImage.mp h).1), fun h => False.elim (hi (hY h))⟩
  · rintro rfl i hi
    by_cases hm' : i ∈ rowImage X A s
    · simpa [hm'] using (cell i hi).mpr hm'
    · simpa [hm'] using (negCell i hi).mpr hm'

private def passivePoint (Y : Finset ℕ) (h : Y.Nonempty) : Point :=
  ⟨Y, ∅, h, by simp, false, by simp⟩

private theorem passive_unique (z : Point) (hz : z.H = ∅) :
    z = passivePoint z.Y z.nonempty := by
  apply point_ext (z := z) (t := passivePoint z.Y z.nonempty) rfl hz
  change z.bit = false
  cases hb : z.bit with
  | false => rfl
  | true =>
    obtain ⟨i, -, hi⟩ := z.bit_ok hb
    simp [hz] at hi

private def encodingSub (X : Finset ℕ) (A : ℕ → Formula) (V : Model) (p : ℕ) : Formula :=
  anyOf (X.powerset.filter (fun Y => ∃ h : Y.Nonempty, V p (passivePoint Y h))) (rowFiber X A)

private theorem encodingSub_atom {v : Formula → Prop} (hc : IsClassical v) (hm : IsMcKinsey v)
    (X : Finset ℕ) (A : ℕ → Formula) (V : Model) (p : ℕ) (s : ℕ → Formula)
    (hn : (rowImage X A s).Nonempty) :
    atSub v s (encodingSub X A V p) ↔ V p (passivePoint _ hn) := by
  unfold encodingSub
  rw [atSub_any hc]
  constructor
  · rintro ⟨Y, hY, hf⟩
    obtain ⟨hy, h, hv⟩ := Finset.mem_filter.mp hY
    obtain rfl := (atSub_fiber hc hm _ (Finset.mem_powerset.mp hy) A).mp hf
    exact hv
  · intro hv
    have hsub : rowImage X A s ⊆ X := fun _ hi => (mem_rowImage.mp hi).1
    exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hn, hv⟩,
      (atSub_fiber hc hm _ hsub A).mpr rfl⟩

private theorem upper_transfer {v : Formula → Prop} (hc : IsClassical v) (hm : IsMcKinsey v)
    {X : Finset ℕ} {A : ℕ → Formula} (hp : RowPartition X A) (V : Model)
    (B : Formula) (s : ℕ → Formula) :
    atSub v s (B.subst (encodingSub X A V)) ↔
      Sat V (passivePoint _ (rowImage_nonempty hp s)) B := by
  induction B generalizing s with
  | atom p => exact encodingSub_atom hc hm X A V p s _
  | bot => exact iff_false_intro hc.1
  | imp B C ihB ihC =>
    change v (Formula.imp _ _) ↔ (_ → _)
    rw [hc.2]
    exact imp_congr (ihB s) (ihC s)
  | box B ih =>
    change v (Formula.box _) ↔ ∀ t, Sees _ t → Sat V t B
    rw [hm _]
    simp only [Formula.subst_comp s]
    constructor
    · intro h t ht
      obtain ⟨u, hu⟩ := rowImage_back hp s t.nonempty ht.1
      have htH : t.H = ∅ := Finset.subset_empty.mp ht.2
      have he : passivePoint _ (rowImage_nonempty hp (fun p => (s p).subst u)) = t := by
        exact (point_ext (z := passivePoint _ (rowImage_nonempty hp (fun p => (s p).subst u)))
          (t := passivePoint t.Y t.nonempty) hu rfl rfl).trans
          (passive_unique t htH).symm
      rw [← he]
      exact (ih _).mp (h u)
    · intro h u
      apply (ih _).mpr
      exact h _ ⟨rowImage_mono X A s u, fun _ h' => h'⟩

theorem row_cell (X : Finset ℕ) (d i : ℕ) (a : Assignment) :
    row a (colorCell X d i) ↔ chooseColor X d a = i := by
  rw [← const_sat_iff_row a _ (endpoint 0), sat_colorCell]

theorem rowPartition_colorCell {X : Finset ℕ} {d : ℕ} (hd : d ∈ X) :
    RowPartition X (colorCell X d) := by
  intro a
  refine ⟨chooseColor X d a, ⟨chooseColor_mem hd a, (row_cell _ _ _ _).mpr rfl⟩, ?_⟩
  rintro i ⟨_, hi⟩
  exact ((row_cell _ _ _ _).mp hi).symm

/-- Every McKinsey valuation has boxed theory contained in Medvedev's logic
(Bacon and Fine, Theorem 13). -/
theorem boxed_subset_med {v : Formula → Prop} (hc : IsClassical v) (hm : IsMcKinsey v) :
    boxedTheory v ⊆ Med := by
  intro B hB V z hz
  obtain ⟨d, hd⟩ := z.nonempty
  let A := colorCell z.Y d
  have hp : RowPartition z.Y A := rowPartition_colorCell hd
  have full : rowImage z.Y A atom = z.Y := by
    ext i
    refine ⟨fun hi => (mem_rowImage.mp hi).1, fun hi => mem_rowImage.mpr ⟨hi, ?_⟩⟩
    let a : Assignment := fun k => k = i + 1
    refine ⟨a, ?_⟩
    rw [subst_id]
    apply (row_cell _ _ _ _).mpr
    exact chooseColor_pure hi (by simp [a])
  have he : passivePoint _ (rowImage_nonempty hp atom) = z := by
    have hzH : z.H = ∅ := hz.resolve_left (by decide)
    exact (point_ext (z := passivePoint _ (rowImage_nonempty hp atom))
      (t := passivePoint z.Y z.nonempty) full rfl rfl).trans
      (passive_unique z hzH).symm
  rw [← he]
  apply (upper_transfer hc hm hp V B atom).mp
  simpa [atSub] using (hm B).mp hB (encodingSub z.Y A V)

end
end McKinsey
