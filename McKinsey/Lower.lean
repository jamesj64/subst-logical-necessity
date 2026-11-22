module

public import McKinsey.Subset

/-! The S4M+ lower bound, with independent soundness proofs for clustered
frames and for the full class of McKinsey valuations. -/
@[expose] public section

namespace McKinsey
open Formula

/-- S4 and the McKinsey axiom as schemes. -/
def axiomT (B : Formula) := imp B.box B
def axiomFour (B : Formula) := imp B.box B.box.box
def axiomM (B : Formula) := imp B.dia.box B.box.dia

/-- Exactly the generating schemes, in addition to normality. Partitions in the
subset scheme are finite, exhaustive and pairwise incompatible collections of
purely propositional formulas. -/
structure ContainsS4MPlus (Γ : Logic) : Prop extends IsNormal Γ where
  T (B : Formula) : axiomT B ∈ Γ
  four (B : Formula) : axiomFour B ∈ Γ
  M (B : Formula) : axiomM B ∈ Γ
  subset {X : Finset ℕ} {A : ℕ → Formula} : X.Nonempty →
    (∀ i ∈ X, (A i).depth = 0) → RowPartition X A → subsetPrinciple X A ∈ Γ

/-- The smallest normal logic containing S4, the McKinsey axiom, and all
instances of the subset principle. -/
def S4MPlus : Logic := {B | ∀ Γ, ContainsS4MPlus Γ → B ∈ Γ}

theorem containsS4MPlus_generated : ContainsS4MPlus S4MPlus where
  taut h _ hΓ := hΓ.taut h
  K B C _ hΓ := hΓ.K B C
  mp hB hBC Γ hΓ := hΓ.mp (hB Γ hΓ) (hBC Γ hΓ)
  nec hB Γ hΓ := hΓ.nec (hB Γ hΓ)
  sub s hB Γ hΓ := hΓ.sub s (hB Γ hΓ)
  T B _ hΓ := hΓ.T B
  four B _ hΓ := hΓ.four B
  M B _ hΓ := hΓ.M B
  subset hX hd hP _ hΓ := hΓ.subset hX hd hP

theorem valM_normal : IsNormal ValM where
  taut h v hc _ s := h (fun B => v (B.subst s)) ⟨hc.1, fun _ _ => hc.2 ..⟩
  K B C v hc hm s := by
    apply (hc.2 ..).mpr
    intro hBC
    apply (hc.2 ..).mpr
    intro hB
    apply (hm _).mpr
    intro t
    exact (hc.2 ..).mp ((hm _).mp hBC t) ((hm _).mp hB t)
  mp hB hBC v hc hm s := (hc.2 ..).mp (hBC v hc hm s) (hB v hc hm s)
  nec h v hc hm s := (hm _).mpr fun t => by
    rw [subst_comp]
    exact h v hc hm _
  sub s h v hc hm t := by
    rw [subst_comp]
    exact h v hc hm _

theorem valM_containsS4MPlus : ContainsS4MPlus ValM where
  toIsNormal := valM_normal
  T B v hc hm s := by
    apply (hc.2 ..).mpr
    intro h
    simpa using (hm _).mp h Formula.atom
  four B v hc hm s := by
    apply (hc.2 ..).mpr
    intro h
    apply (hm _).mpr
    intro t
    apply (hm _).mpr
    intro u
    rw [subst_comp]
    exact (hm _).mp h _
  M B v hc hm s := by
    classical
    apply (hc.2 ..).mpr
    intro h
    let a : Assignment := fun _ => False
    have hg := (hm _).mp h (fun p => truthConstant (a p))
    have hr := (grounded_row hc hm a (B.subst s).dia).mp hg
    exact (diaBox_iff_row hc hm _).mpr ⟨a, by simpa [dia, neg, row] using hr⟩
  subset _ _ := subsetPrinciple_mem_ValM

theorem S4MPlus_subset_ValM : S4MPlus ⊆ ValM := fun _ h => h ValM valM_containsS4MPlus

theorem L_containsS4MPlus : ContainsS4MPlus L where
  toIsNormal := theory_normal true
  T _ _ z _ h := h z (Sees.refl z)
  four _ _ _ _ h _ ht _ hu := h _ (ht.trans hu)
  M B V z _ h := by
    obtain ⟨i, hi⟩ := z.nonempty
    have he : Sees z (endpoint i) := ⟨Finset.singleton_subset_iff.mpr hi, Finset.empty_subset _⟩
    obtain ⟨t, ht, hB⟩ := (sat_dia ..).mp (h _ he)
    rw [endpoint_only ht] at hB
    exact (sat_dia ..).mpr ⟨endpoint i, he, fun u hu => endpoint_only hu ▸ hB⟩
  subset _ _ := subsetPrinciple_mem_L

/-- The direct frame-theoretic proof of the paper's direct lower bound. -/
theorem S4MPlus_subset_L : S4MPlus ⊆ L := fun _ h => h L L_containsS4MPlus

end McKinsey
