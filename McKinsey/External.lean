module

public import McKinsey.Lower
public import McKinsey.Results

@[expose] public section

namespace McKinsey

/-- External validity is the intersection of the boxed theories of all
classical McKinsey valuations. -/
theorem valM_eq_intersection :
    ValM = ⋂ (v : Formula → Prop) (_ : IsClassical v) (_ : IsMcKinsey v), boxedTheory v := by
  ext A
  simp only [Set.mem_iInter]
  exact ⟨fun h v hc hm => (hm A).mpr (h v hc hm),
    fun h v hc hm => (hm A).mp (h v hc hm)⟩

theorem ValM_subset_L : ValM ⊆ L := by
  intro A hA
  let a : Assignment := fun _ => False
  have h := canonical_mckinsey true a
  exact (h A).mpr (hA _ (eval_classical L a) h)

/-- Bounds from the two-copy construction. -/
theorem full_substitution_logic :
    S4MPlus ⊆ ValM ∧ ValM ⊆ L ∧ L ⊂ Med ∧
      (∀ p, (Formula.atom p).grz ∉ ValM) ∧ ValM ≠ Med := by
  have hg (p) := fun h => grz_atom_not_mem_L p (ValM_subset_L h)
  exact ⟨S4MPlus_subset_ValM, ValM_subset_L, strict_inclusion, hg,
    fun he => hg 0 (he ▸ grz_mem_Med _)⟩

/-- The original conditional characterization at the two-copy stage.
The cluster hierarchy gives the sharper bound in ClusterWitness. -/
theorem external_fixed_of_eq_L (h : ValM = L) :
    metaLogic ValM = ValM ∧ ∀ a, IsMcKinsey (eval ValM a) := by
  rw [h]
  exact ⟨fixed_points.1, canonical_mckinsey true⟩

end McKinsey
