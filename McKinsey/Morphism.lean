module

public import McKinsey.Core

/-! The bounded morphism of Section 3.2.  A coloring supplies the first coordinate.
Only marked active vertices whose color belongs to the target active set contribute
to the second coordinate. At a duplicated image the source truth value selects a copy. -/

@[expose] public section

namespace McKinsey

noncomputable def markedColors (c : ℕ → ℕ) (T : Finset ℕ) (m : ℕ → Prop)
    (H : Finset ℕ) : Finset ℕ := by
  classical
  exact ((H.filter m).image c) ∩ T

theorem mem_markedColors {c : ℕ → ℕ} {T : Finset ℕ} {m : ℕ → Prop}
    {H : Finset ℕ} {i : ℕ} :
    i ∈ markedColors c T m H ↔ i ∈ T ∧ ∃ u ∈ H, m u ∧ c u = i := by
  classical
  simp only [markedColors, Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨u, ⟨hu, hm⟩, hc⟩, hi⟩
    exact ⟨hi, u, hu, hm, hc⟩
  · rintro ⟨hi, u, hu, hm, hc⟩
    exact ⟨⟨u, ⟨hu, hm⟩, hc⟩, hi⟩

noncomputable def colorMap (c : ℕ → ℕ) (T : Finset ℕ) (m : ℕ → Prop)
    (bit : Point → Bool) (z : Point) : Point := by
  classical
  let I := z.Y.image c
  let J := markedColors c T m z.H
  refine ⟨I, J, z.nonempty.image c, ?_, if Dup I J then bit z else false, ?_⟩
  · intro i hi
    obtain ⟨_, u, hu, _, hc⟩ := mem_markedColors.mp hi
    exact Finset.mem_image.mpr ⟨u, z.active_le hu, hc⟩
  · by_cases d : Dup I J <;> simp [d]

theorem colorMap_mem_vertices {c : ℕ → ℕ} {T : Finset ℕ} {m : ℕ → Prop}
    {bit : Point → Bool} {z : Point} {i : ℕ} :
    i ∈ (colorMap c T m bit z).Y ↔ ∃ u ∈ z.Y, c u = i :=
  Finset.mem_image

theorem colorMap_mem_active {c : ℕ → ℕ} {T : Finset ℕ} {m : ℕ → Prop}
    {bit : Point → Bool} {z : Point} {i : ℕ} :
    i ∈ (colorMap c T m bit z).H ↔ i ∈ T ∧ ∃ u ∈ z.H, m u ∧ c u = i :=
  mem_markedColors

theorem colorMap_bit_of_dup {c : ℕ → ℕ} {T : Finset ℕ} {m : ℕ → Prop}
    {bit : Point → Bool} {z : Point}
    (h : Dup (colorMap c T m bit z).Y (colorMap c T m bit z).H) :
    (colorMap c T m bit z).bit = bit z := by
  classical
  exact ite_eq_left h

theorem colorMap_eq_iff {c : ℕ → ℕ} {T : Finset ℕ} {m : ℕ → Prop}
    {bit : Point → Bool} {z t : Point} :
    colorMap c T m bit z = t ↔
      (∀ i, i ∈ t.Y ↔ ∃ u ∈ z.Y, c u = i) ∧
      (∀ i, i ∈ t.H ↔ i ∈ T ∧ ∃ u ∈ z.H, m u ∧ c u = i) ∧
      (Dup t.Y t.H → bit z = t.bit) := by
  constructor
  · rintro rfl
    exact ⟨fun _ => colorMap_mem_vertices, fun _ => colorMap_mem_active,
      fun d => (colorMap_bit_of_dup d).symm⟩
  · rintro ⟨hy, hh, hb⟩
    have ey : (colorMap c T m bit z).Y = t.Y :=
      Finset.ext fun i => colorMap_mem_vertices.trans (hy i).symm
    have eh : (colorMap c T m bit z).H = t.H :=
      Finset.ext fun i => colorMap_mem_active.trans (hh i).symm
    apply point_ext ey eh
    by_cases hd : Dup t.Y t.H
    · exact (colorMap_bit_of_dup (ey ▸ eh ▸ hd)).trans (hb hd)
    · have h₁ := (colorMap c T m bit z).bit_ok
      have h₂ := t.bit_ok
      rw [ey, eh] at h₁
      cases hb₁ : (colorMap c T m bit z).bit <;> cases hb₂ : t.bit <;>
        simp_all

/-- Forth: a source successor loses colors and marked colors. -/
theorem colorMap_forth (c : ℕ → ℕ) (T : Finset ℕ) (m : ℕ → Prop)
    (bit : Point → Bool) {z y : Point} (h : Sees z y) :
    Sees (colorMap c T m bit z) (colorMap c T m bit y) := by
  constructor
  · intro i hi
    obtain ⟨u, hu, hc⟩ := colorMap_mem_vertices.mp hi
    exact colorMap_mem_vertices.mpr ⟨u, h.1 hu, hc⟩
  · intro i hi
    obtain ⟨hiT, u, hu, hm, hc⟩ := colorMap_mem_active.mp hi
    exact colorMap_mem_active.mpr ⟨hiT, u, h.2 hu, hm, hc⟩

/-- Back: at an ordinary coordinate retain *all* eligible representatives.
A duplicated singleton needs just one marked representative, at the requested bit. -/
theorem colorMap_back (c : ℕ → ℕ) (T : Finset ℕ) (m : ℕ → Prop)
    (bit : Point → Bool) (hb : ∀ u, m u → ∀ b, ∃ k, bit (active u k) = b)
    {z t : Point} (h : Sees (colorMap c T m bit z) t) :
    ∃ y, Sees z y ∧ colorMap c T m bit y = t := by
  classical
  by_cases hd : Dup t.Y t.H
  · obtain ⟨i, hY, hH⟩ := hd
    have hi : i ∈ t.H := by simp [hH]
    obtain ⟨hiT, u, hu, hm, hc⟩ := colorMap_mem_active.mp (h.2 hi)
    obtain ⟨k, hk⟩ := hb u hm t.bit
    refine ⟨active u k, ⟨?_, ?_⟩, colorMap_eq_iff.mpr ⟨?_, ?_, fun _ => hk⟩⟩
    · simpa [active] using z.active_le hu
    · simpa [active] using hu
    · intro j
      simp [hY, active, hc, eq_comm]
    · intro j
      simp only [hH, active, Finset.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨hiT, u, rfl, hm, hc⟩
      · rintro ⟨_, w, rfl, _, hw⟩
        exact hw.symm.trans hc
  · let Y := z.Y.filter fun u => c u ∈ t.Y
    let H := z.H.filter fun u => m u ∧ c u ∈ t.H
    have ne : Y.Nonempty := by
      obtain ⟨i, hi⟩ := t.nonempty
      obtain ⟨u, hu, rfl⟩ := colorMap_mem_vertices.mp (h.1 hi)
      exact ⟨u, Finset.mem_filter.mpr ⟨hu, hi⟩⟩
    have sub : H ⊆ Y := by
      intro u hu
      obtain ⟨huz, _, hcu⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨z.active_le huz, t.active_le hcu⟩
    let y : Point := ⟨Y, H, ne, sub, false, by simp⟩
    refine ⟨y, ⟨Finset.filter_subset _ _, Finset.filter_subset _ _⟩,
      colorMap_eq_iff.mpr ⟨?_, ?_, fun d => (hd d).elim⟩⟩
    · intro i
      constructor
      · intro hi
        obtain ⟨u, hu, rfl⟩ := colorMap_mem_vertices.mp (h.1 hi)
        exact ⟨u, Finset.mem_filter.mpr ⟨hu, hi⟩, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact (Finset.mem_filter.mp hu).2
    · intro i
      constructor
      · intro hi
        obtain ⟨hiT, u, hu, hm, rfl⟩ := colorMap_mem_active.mp (h.2 hi)
        exact ⟨hiT, u, Finset.mem_filter.mpr ⟨hu, hm, hi⟩, hm, rfl⟩
      · rintro ⟨_, u, hu, _, rfl⟩
        exact (Finset.mem_filter.mp hu).2.2

/-- All images lie in the cone of a target root when all vertex colors are available. -/
theorem colorMap_range (c : ℕ → ℕ) (r : Point) (m : ℕ → Prop)
    (bit : Point → Bool) (hc : ∀ u, c u ∈ r.Y) (z : Point) :
    Sees r (colorMap c r.H m bit z) := by
  constructor
  · intro i hi
    obtain ⟨u, _, rfl⟩ := colorMap_mem_vertices.mp hi
    exact hc u
  · exact fun _ hi => (colorMap_mem_active.mp hi).1

end McKinsey
