module

public import McKinsey.EdgeClusterIncomparable
public import McKinsey.JointOmission

/-! Finite intersections of attainable theories need not be attainable. In fact
a nonempty finite intersection is attainable exactly when one of its members
already is the intersection. This does not rule out a least fixed point. -/

@[expose] public section

namespace McKinsey.FixedIntersection

open Formula

/-- A fixed theory contains a finite disjunction of boxes exactly when
it contains one of their bodies. -/
theorem mem_boxed_panel_iff {Γ : Logic} (fixed : metaLogic Γ = Γ)
    (S : Finset Formula) : anyOf S box ∈ Γ ↔ ∃ A ∈ S, A ∈ Γ := by
  let a : Assignment := fun _ => False
  let v := eval Γ a
  have hm : IsMcKinsey v := fixed_iff_every_assignment.mp fixed a
  have hn : IsNormal Γ := boxedTheory_normal (eval_classical Γ a) hm
  constructor
  · intro h
    have hv := (hm (anyOf S box)).mp h atom
    simpa only [subst_id, v, eval_anyOf, eval_box] using hv
  · rintro ⟨A, hAS, ha⟩
    have imp_mem : imp A.box (anyOf S box) ∈ Γ := hn.taut fun w hw => by
      apply (hw.2 ..).mpr
      intro h
      rw [classical_determined hw] at h ⊢
      exact (eval_anyOf ..).mpr ⟨A, hAS, h⟩
    exact hn.mp (hn.nec ha) imp_mem

/-- The forward meta-logic inclusion at an arbitrary intersection of fixed
points is equivalent to finite joint omission by that same family. Equivalently,
the intersection must belong to the family's closure in the pointwise topology. -/
theorem inter_subset_meta_iff_joint_omission {ι : Type*} (T : ι → Logic)
    (fixed : ∀ i, metaLogic (T i) = T i) :
    (⋂ i, T i) ⊆ metaLogic (⋂ i, T i) ↔
      ∀ S : Finset Formula, (∀ A ∈ S, A ∉ ⋂ i, T i) →
        ∃ i, ∀ A ∈ S, A ∉ T i := by
  classical
  constructor
  · intro inclusion S missing
    by_contra! hit
    have common : anyOf S box ∈ ⋂ i, T i :=
      Set.mem_iInter.mpr fun i => (mem_boxed_panel_iff (fixed i) S).mpr (hit i)
    let a : Assignment := fun _ => False
    have root := inclusion common (eval (⋂ i, T i) a) (eval_classical ..) rfl atom
    simp only [subst_id, eval_anyOf, eval_box] at root
    obtain ⟨A, ha, hall⟩ := root
    exact missing A ha hall
  · intro joint A hA v hc hΓ s
    obtain ⟨S, hS⟩ := eval_finite_box_support (A.subst s)
    let missing := S.filter fun B => B ∉ ⋂ i, T i
    obtain ⟨i, omits⟩ := joint missing fun _ h => (Finset.mem_filter.mp h).2
    have agree (B : Formula) (hB : B ∈ S) : B ∈ (⋂ i, T i) ↔ B ∈ T i := by
      refine ⟨fun h => Set.mem_iInter.mp h i, ?_⟩
      intro hi
      by_contra hn
      exact omits B (Finset.mem_filter.mpr ⟨hB, hn⟩) hi
    let a := atoms v
    have hm := fixed_iff_every_assignment.mp (fixed i) a
    have truth := (hm A).mp (Set.mem_iInter.mp hA i) s
    have equal : v = eval (⋂ i, T i) a := (classical_determined hc).trans (by rw [hΓ])
    exact equal ▸ (hS _ _ a agree).mpr truth

/-- A nonempty downward-directed family automatically satisfies the forward
inclusion at its intersection. The reverse inclusion is not asserted. -/
theorem directed_inter_subset_meta {ι : Type*} [Nonempty ι] (T : ι → Logic)
    (fixed : ∀ i, metaLogic (T i) = T i)
    (directed : ∀ i j, ∃ k, T k ⊆ T i ∧ T k ⊆ T j) :
    (⋂ i, T i) ⊆ metaLogic (⋂ i, T i) := by
  classical
  apply (inter_subset_meta_iff_joint_omission T fixed).mpr
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨Classical.choice ‹Nonempty ι›, by simp⟩
  | insert A S _ ih =>
    intro outside
    obtain ⟨i, hi⟩ := ih fun _ h => outside _ (Finset.mem_insert_of_mem h)
    have hx := outside A (Finset.mem_insert_self ..)
    simp only [Set.mem_iInter, not_forall] at hx
    obtain ⟨j, hj⟩ := hx
    obtain ⟨k, ki, kj⟩ := directed i j
    refine ⟨k, fun B hB hb => ?_⟩
    rcases Finset.mem_insert.mp hB with rfl | h
    · exact hj (kj hb)
    · exact hi B h (ki hb)

/-- A finite family satisfies even the forward inclusion exactly when it has
a least member. (The empty intersection, the inconsistent logic, is not fixed.) -/
theorem finite_inter_subset_meta_iff {ι : Type*} [Fintype ι] (T : ι → Logic)
    (fixed : ∀ i, metaLogic (T i) = T i) :
    (⋂ i, T i) ⊆ metaLogic (⋂ i, T i) ↔ ∃ i, T i = ⋂ j, T j := by
  classical
  constructor
  · intro h
    by_contra! hn
    have witness (i : ι) : ∃ A, A ∈ T i ∧ A ∉ ⋂ j, T j := by
      by_contra! no
      exact hn i (Set.Subset.antisymm (fun A ha => no A ha) (Set.iInter_subset T i))
    choose f hmem hout using witness
    let S := Finset.univ.image f
    have missing : ∀ A ∈ S, A ∉ ⋂ j, T j := by
      intro A hA
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
      exact hout i
    obtain ⟨i, hi⟩ := (inter_subset_meta_iff_joint_omission T fixed).mp h S missing
    exact hi (f i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) (hmem i)
  · rintro ⟨i, e⟩
    rw [← e]
    rw [fixed i]

theorem finite_inter_fixed_iff {ι : Type*} [Fintype ι] (T : ι → Logic)
    (fixed : ∀ i, metaLogic (T i) = T i) :
    metaLogic (⋂ i, T i) = (⋂ i, T i) ↔ ∃ i, T i = ⋂ j, T j := by
  constructor
  · intro h
    exact (finite_inter_subset_meta_iff T fixed).mp (by rw [h])
  · rintro ⟨i, e⟩
    rw [← e]
    exact fixed i

theorem binary_inter_fixed_iff {Γ Δ : Logic}
    (fΓ : metaLogic Γ = Γ) (fΔ : metaLogic Δ = Δ) :
    metaLogic (Γ ∩ Δ) = Γ ∩ Δ ↔ Γ ⊆ Δ ∨ Δ ⊆ Γ := by
  let T : Bool → Logic := fun b => if b then Γ else Δ
  have fixed : ∀ i, metaLogic (T i) = T i := by
    intro i; cases i <;> simp [T, fΓ, fΔ]
  have e : (⋂ i, T i) = Γ ∩ Δ := by
    ext A
    simp [T, Set.mem_iInter, and_comm]
  rw [← e, finite_inter_fixed_iff T fixed, e]
  constructor
  · rintro ⟨i, hi⟩; cases i
    · exact Or.inr (fun _ h => (show _ ∈ Γ ∩ Δ from hi ▸ h).1)
    · exact Or.inl (fun _ h => (show _ ∈ Γ ∩ Δ from hi ▸ h).2)
  · rintro (h | h)
    · exact ⟨true, (Set.inter_eq_left.mpr h).symm⟩
    · exact ⟨false, (Set.inter_eq_right.mpr h).symm⟩

/-- The explicit upper bound K ∩ Lω on external validity is not a fixed point. -/
theorem edge_inter_limit_not_fixed :
    metaLogic (EdgeCluster.K ∩ ClusterSize.omegaStage) ≠
      EdgeCluster.K ∩ ClusterSize.omegaStage := by
  intro h
  rcases (binary_inter_fixed_iff EdgeCluster.K_fixed
    ClusterSize.hierarchy_fixed_points.2).mp h with h' | h'
  · exact EdgeCluster.K_incomparable_omegaStage.1 h'
  · exact EdgeCluster.K_incomparable_omegaStage.2 h'

end McKinsey.FixedIntersection
