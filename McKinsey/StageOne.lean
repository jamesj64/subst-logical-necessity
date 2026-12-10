module

public import McKinsey.ClusterSize
public import McKinsey.Companion

/-! Identification of the first stage using the two-token bounded morphism. -/

@[expose] public section

namespace McKinsey.ClusterSize
open TokenCover

variable {n q : ℕ} {T : Finset (Fin n)} {extra : Fin n → Fin (q + 1)}
private abbrev Source (w : World n q T extra) := FrameWorld (bothTokens w.vertices w.active) ∅

private theorem copy_zero (h : ∀ i ∈ T, (extra i).val < 1) (z : World n q T extra) :
    z.copy.val = 0 := by
  by_contra hn
  obtain ⟨i, _, ha, hi⟩ := z.copy_ok hn
  have hiT := z.allowed (ha ▸ Finset.mem_singleton_self i)
  have := h i hiT
  have : z.copy.val ≤ (extra i).val := hi
  omega

private theorem single_ext (h : ∀ i ∈ T, (extra i).val < 1) {x y : World n q T extra}
    (hy : x.vertices = y.vertices) (hh : x.active = y.active) : x = y := by
  have hc : x.copy = y.copy := Fin.ext ((copy_zero h x).trans (copy_zero h y).symm)
  cases x; cases y; congr

private def project {w : World n q T extra} (s : Source w) : World n q T extra where
  vertices := vertices s.Y
  active := TokenCover.active s.Y
  nonempty := s.nonempty.image _
  active_le := Finset.filter_subset _ _
  allowed := ((forth (both_rep w.active_le) (coords_rep s.Y) s.vertices).2).trans w.allowed
  copy := 0
  copy_ok := by simp

private theorem project_eq (h : ∀ i ∈ T, (extra i).val < 1) {w : World n q T extra}
    (s : Source w) (t : World n q T extra) (hr : Represents s.Y t.vertices t.active) :
    project s = t := by
  have h₁ := forth hr (coords_rep s.Y) (fun _ hi => hi)
  have h₂ := forth (coords_rep s.Y) hr (fun _ hi => hi)
  exact single_ext h (Finset.Subset.antisymm h₁.1 h₂.1) (Finset.Subset.antisymm h₁.2 h₂.2)

private theorem token_truth (h : ∀ i ∈ T, (extra i).val < 1) {w : World n q T extra}
    (V : ℕ → World n q T extra → Prop) (s : Source w) (A : Formula) :
    FrameWorld.satisfies (fun p t => V p (project t)) s A ↔ orderSat V (project s) A := by
  induction A generalizing s with
  | atom | bot => rfl
  | imp A B ihA ihB => exact imp_congr (ihA s) (ihB s)
  | box A ih =>
    constructor
    · intro hall t ht
      obtain ⟨U, hU, hUS, hu⟩ := back (coords_rep s.Y) t.nonempty t.active_le ht.1 ht.2
      let u : Source w := ⟨U, ∅, hU, hUS.trans s.vertices, fun _ hi => hi,
        Finset.empty_subset _, false, by simp⟩
      exact project_eq h u t hu ▸ (ih u).mp (hall u ⟨hUS, Finset.empty_subset _⟩)
    · intro hall u hu
      exact (ih u).mpr (hall _ (forth (coords_rep s.Y) (coords_rep u.Y) hu.1))

/-- The first stage equals modal Medvedev logic, including formulas outside the
Gödel–Tarski fragment. -/
theorem stage_one_eq_Med : stage 1 = Med := by
  apply Set.Subset.antisymm (stage_subset_Med 1)
  intro A h n q T extra hb V w
  have rep := both_rep w.active_le
  obtain ⟨i, hi⟩ := w.nonempty
  have hn : (bothTokens w.vertices w.active).Nonempty :=
    ((rep.1 i).mp hi).elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
  let s : Source w := ⟨bothTokens w.vertices w.active, ∅, hn, fun _ hi => hi,
    fun _ hi => hi, Finset.empty_subset _, false, by simp⟩
  have valid := FrameWorld.valid_on_frame (FrameWorld.vertexNames (Fin n × Bool)) hn
    (Finset.empty_subset _) (Or.inr rfl) h (fun p t => V p (project t)) s
  exact project_eq hb s w rep ▸ (token_truth hb V s A).mp valid

private abbrev Skeleton (T : Finset (Fin n)) := World n 0 T (fun _ => 0)

private def represent (s : Skeleton T) : World n q T extra :=
  ⟨s.vertices, s.active, s.nonempty, s.active_le, s.allowed, 0, by simp⟩

private def forgetCopies (z : World n q T extra) : Skeleton T :=
  ⟨z.vertices, z.active, z.nonempty, z.active_le, z.allowed, 0, by simp⟩

private def stableAtoms (V : ℕ → World n q T extra → Prop) (p : ℕ) (s : Skeleton T) :=
  orderSat V (represent s) (.box (.atom p))

private theorem skeleton_truth (V : ℕ → World n q T extra → Prop) (s : Skeleton T)
    (z : World n q T extra) (hY : s.vertices = z.vertices) (hH : s.active = z.active)
    (A : Formula) : orderSat (stableAtoms V) s (A.subst fun p => .box (.atom p)) ↔
      orderSat V z (A.subst fun p => .box (.atom p)) := by
  induction A generalizing s z with
  | atom p =>
    constructor
    · intro h y hy
      exact h s le_rfl y ⟨hY ▸ hy.1, hH ▸ hy.2⟩
    · intro h r hr y hy
      exact h y ⟨hy.1.trans (hY ▸ hr.1), hy.2.trans (hH ▸ hr.2)⟩
  | bot => rfl
  | imp A B ihA ihB => exact imp_congr (ihA s z hY hH) (ihB s z hY hH)
  | box A ih =>
    constructor
    · intro h y hy
      exact (ih (forgetCopies y) y rfl rfl).mp (h _ ⟨hY ▸ hy.1, hH ▸ hy.2⟩)
    · intro h r hr
      exact (ih r (represent r) rfl rfl).mpr (h _ ⟨hY ▸ hr.1, hH ▸ hr.2⟩)

/-- All multiplicities, even with no common finite bound, have the same
boxed-atomic fragment as the ordinary Medvedev frames. -/
theorem boxed_atoms_mem_omega_iff (A : Formula) :
    (A.subst fun p => .box (.atom p)) ∈ omegaStage ↔
    (A.subst fun p => .box (.atom p)) ∈ Med := by
  constructor
  · intro h
    exact stage_subset_Med 1 (fun n q T extra _ => h n q T extra)
  · intro h n q T extra V z
    rw [← stage_one_eq_Med] at h
    exact (skeleton_truth V (forgetCopies z) z rfl rfl A).mp
      (h n 0 T (fun _ => 0) (fun _ _ => by decide) (stableAtoms V) _)

theorem translate_mem_omega_iff (A : Companion.IntFormula) :
    A.translate ∈ omegaStage ↔ A ∈ Companion.IntFormula.ML :=
  (boxed_atoms_mem_omega_iff A.modalConnectives).trans A.translate_mem_Med_iff

theorem translate_mem_stage_iff (k : ℕ) (A : Companion.IntFormula) :
    A.translate ∈ stage k ↔ A ∈ Companion.IntFormula.ML :=
  ⟨fun h => A.translate_mem_Med_iff.mp (stage_subset_Med k h),
   fun h n q T extra _ => (translate_mem_omega_iff A).mpr h n q T extra⟩

end McKinsey.ClusterSize
