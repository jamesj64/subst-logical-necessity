module

public import McKinsey.ClusterSize

/-! The coordinate map for countermodel encoding with arbitrary finite
multiplicities. Target colors come from the source endpoints. Marked source
vertices supply all copies of an active singleton whenever back needs them. -/

@[expose] public section
namespace McKinsey.ClusterSize

variable {n q b d : ℕ} {T : Finset (Fin n)} {A : Finset (Fin b)}
    {extra : Fin n → Fin (q + 1)} {capacity : Fin b → Fin (d + 1)}

noncomputable def mappedCopy (capacity : Fin b → Fin (d + 1))
    (I J : Finset (Fin b)) (l : ℕ) : Fin (d + 1) := by
  classical
  exact if h : ∃ i, I = {i} ∧ J = {i} ∧ l ≤ (capacity i).val
    then ⟨l, lt_of_le_of_lt h.choose_spec.2.2 (capacity h.choose).isLt⟩ else 0

theorem mappedCopy_ok (capacity : Fin b → Fin (d + 1))
    (I J : Finset (Fin b)) (l : ℕ) (h : (mappedCopy capacity I J l).val ≠ 0) :
    ∃ i, I = {i} ∧ J = {i} ∧ mappedCopy capacity I J l ≤ capacity i := by
  classical
  unfold mappedCopy at *
  split at h
  next yes =>
    simp only [dite_eq_left yes]
    exact yes
  next => exact (h rfl).elim

private theorem mappedCopy_single (capacity : Fin b → Fin (d + 1)) (i : Fin b) (l : ℕ) :
    (mappedCopy capacity {i} {i} l).val = if l ≤ (capacity i).val then l else 0 := by
  classical
  by_cases h : l ≤ (capacity i).val <;> simp [mappedCopy, Finset.singleton_inj, h]

noncomputable def retainedColors (c : Fin n → Fin b) (K : Finset (Fin b))
    (mark : Fin n → Prop) (H : Finset (Fin n)) : Finset (Fin b) := by
  classical
  exact ((H.filter mark).image c) ∩ K

theorem mem_retainedColors {c : Fin n → Fin b} {K : Finset (Fin b)}
    {mark : Fin n → Prop} {H : Finset (Fin n)} {i : Fin b} :
    i ∈ retainedColors c K mark H ↔ i ∈ K ∧ ∃ u ∈ H, mark u ∧ c u = i := by
  classical
  simp only [retainedColors, Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨u, ⟨hu, hm⟩, hc⟩, hi⟩
    exact ⟨hi, u, hu, hm, hc⟩
  · rintro ⟨hi, u, hu, hm, hc⟩
    exact ⟨⟨u, ⟨hu, hm⟩, hc⟩, hi⟩

/-- Surplus and spare labels map to copy zero. At ordinary image coordinates
zero is the unique copy, independently of the source label. -/
noncomputable def mapWorld (r : World b d A capacity) (c : Fin n → Fin b)
    (mark : Fin n → Prop) (label : World n q T extra → ℕ) (z : World n q T extra) :
    World b d A capacity := by
  classical
  let I := z.vertices.image c
  let J := retainedColors c r.active mark z.active
  refine ⟨I, J, z.nonempty.image c, ?_, ?_, mappedCopy capacity I J (label z),
    mappedCopy_ok capacity I J (label z)⟩
  · intro i hi
    obtain ⟨_, u, hu, _, hc⟩ := mem_retainedColors.mp hi
    exact Finset.mem_image.mpr ⟨u, z.active_le hu, hc⟩
  · exact fun _ hi => r.allowed (mem_retainedColors.mp hi).1

variable {r : World b d A capacity} {c : Fin n → Fin b} {mark : Fin n → Prop}
  {label : World n q T extra → ℕ} {y z : World n q T extra} {t : World b d A capacity}

theorem mapWorld_mem_vertices {i : Fin b} :
    i ∈ (mapWorld r c mark label z).vertices ↔ ∃ u ∈ z.vertices, c u = i := Finset.mem_image

theorem mapWorld_mem_active {i : Fin b} : i ∈ (mapWorld r c mark label z).active ↔
    i ∈ r.active ∧ ∃ u ∈ z.active, mark u ∧ c u = i := mem_retainedColors

private theorem mapWorld_copy_single {i : Fin b}
    (hv : (mapWorld r c mark label z).vertices = {i}) (ha : (mapWorld r c mark label z).active = {i}) :
    (mapWorld r c mark label z).copy.val = if label z ≤ (capacity i).val then label z else 0 := by
  change z.vertices.image c = _ at hv
  change retainedColors c r.active mark z.active = _ at ha
  change (mappedCopy _ _ _ _).val = _
  rw [hv, ha, mappedCopy_single]

/-- Coordinate membership plus the copy selector describes each point fiber. -/
theorem mapWorld_eq_iff : mapWorld r c mark label z = t ↔
    (∀ i, i ∈ t.vertices ↔ ∃ u ∈ z.vertices, c u = i) ∧
    (∀ i, i ∈ t.active ↔ i ∈ r.active ∧ ∃ u ∈ z.active, mark u ∧ c u = i) ∧
    (∀ i, t.vertices = {i} → t.active = {i} →
      (if label z ≤ (capacity i).val then label z else 0) = t.copy.val) := by
  constructor
  · rintro rfl
    exact ⟨fun _ => mapWorld_mem_vertices, fun _ => mapWorld_mem_active,
      fun _ hv ha => (mapWorld_copy_single hv ha).symm⟩
  · rintro ⟨hy, hh, hb⟩
    have hv : (mapWorld r c mark label z).vertices = t.vertices :=
      Finset.ext fun i => mapWorld_mem_vertices.trans (hy i).symm
    have ha : (mapWorld r c mark label z).active = t.active :=
      Finset.ext fun i => mapWorld_mem_active.trans (hh i).symm
    have hc : (mapWorld r c mark label z).copy = t.copy := by
      apply Fin.ext
      by_cases hd : ∃ i, t.vertices = {i} ∧ t.active = {i}
      · obtain ⟨i, hy', hh'⟩ := hd
        exact (mapWorld_copy_single (hv.trans hy') (ha.trans hh')).trans (hb i hy' hh')
      · have zero (x : World b d A capacity) (h1 : x.vertices = t.vertices)
            (h2 : x.active = t.active) : x.copy.val = 0 := by
          by_contra hn
          obtain ⟨i, hI, hJ, _⟩ := x.copy_ok hn
          exact hd ⟨i, h1.symm.trans hI, h2.symm.trans hJ⟩
        exact (zero _ hv ha).trans (zero t rfl rfl).symm
    cases e : mapWorld r c mark label z
    cases t
    simp_all

theorem mapWorld_forth (h : z ≤ y) : mapWorld r c mark label z ≤ mapWorld r c mark label y := by
  constructor
  · intro i hi
    obtain ⟨u, hu, hc⟩ := mapWorld_mem_vertices.mp hi
    exact mapWorld_mem_vertices.mpr ⟨u, h.1 hu, hc⟩
  · intro i hi
    obtain ⟨hiT, u, hu, hm, hc⟩ := mapWorld_mem_active.mp hi
    exact mapWorld_mem_active.mpr ⟨hiT, u, h.2 hu, hm, hc⟩

theorem mapWorld_range (hc : ∀ u, c u ∈ r.vertices) (z : World n q T extra) :
    r ≤ mapWorld r c mark label z := by
  constructor
  · intro i hi
    obtain ⟨u, _, rfl⟩ := mapWorld_mem_vertices.mp hi
    exact hc u
  · exact fun _ hi => (mapWorld_mem_active.mp hi).1

/-- Back holds in every cone, including an active singleton of multiplicity
one. A marked representative realizes every required target copy. -/
theorem mapWorld_back (supply : ∀ u, u ∈ T → mark u → c u ∈ r.active →
      ∀ j : ℕ, j ≤ (capacity (c u)).val →
        ∃ w : World n q T extra, w.vertices = {u} ∧ w.active = {u} ∧ label w = j)
    (h : mapWorld r c mark label z ≤ t) : ∃ y, z ≤ y ∧ mapWorld r c mark label y = t := by
  classical
  by_cases hd : ∃ i, t.vertices = {i} ∧ t.active = {i}
  · obtain ⟨i, hY, hH⟩ := hd
    have hi : i ∈ t.active := by simp [hH]
    obtain ⟨hiT, u, hu, hm, hc⟩ := mapWorld_mem_active.mp (h.2 hi)
    have cap : t.copy.val ≤ (capacity i).val := by
      by_cases zero : t.copy.val = 0
      · simp [zero]
      · obtain ⟨j, hv, _, le⟩ := t.copy_ok zero
        simpa [Finset.singleton_inj.mp (hv.symm.trans hY)] using le
    obtain ⟨w, hwv, hwa, hl⟩ := supply u (z.allowed hu) hm (hc ▸ hiT) t.copy.val (hc ▸ cap)
    refine ⟨w, ⟨?_, ?_⟩, mapWorld_eq_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · simpa [hwv] using z.active_le hu
    · simpa [hwa] using hu
    · intro j
      simp [hY, hwv, hc, eq_comm]
    · intro j
      simp only [hH, hwa, Finset.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨hiT, u, rfl, hm, hc⟩
      · rintro ⟨_, a, rfl, _, e⟩
        exact e.symm.trans hc
    · intro j hv _
      have ij := Finset.singleton_inj.mp (hv.symm.trans hY)
      simp [ij, hl, cap]
  · let Y := z.vertices.filter fun u => c u ∈ t.vertices
    let H := z.active.filter fun u => mark u ∧ c u ∈ t.active
    have ne : Y.Nonempty := by
      obtain ⟨i, hi⟩ := t.nonempty
      obtain ⟨u, hu, rfl⟩ := mapWorld_mem_vertices.mp (h.1 hi)
      exact ⟨u, Finset.mem_filter.mpr ⟨hu, hi⟩⟩
    have sub : H ⊆ Y := by
      intro u hu
      obtain ⟨hu', _, hc⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨z.active_le hu', t.active_le hc⟩
    let y : World n q T extra := ⟨Y, H, ne, sub, (Finset.filter_subset _ _).trans z.allowed,
      0, by simp⟩
    refine ⟨y, ⟨Finset.filter_subset _ _, Finset.filter_subset _ _⟩,
      mapWorld_eq_iff.mpr ⟨?_, ?_, fun i hI hJ => (hd ⟨i, hI, hJ⟩).elim⟩⟩
    · intro i
      constructor
      · intro hi
        obtain ⟨u, hu, rfl⟩ := mapWorld_mem_vertices.mp (h.1 hi)
        exact ⟨u, Finset.mem_filter.mpr ⟨hu, hi⟩, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact (Finset.mem_filter.mp hu).2
    · intro i
      constructor
      · intro hi
        obtain ⟨hiT, u, hu, hm, rfl⟩ := mapWorld_mem_active.mp (h.2 hi)
        exact ⟨hiT, u, Finset.mem_filter.mpr ⟨hu, hm, hi⟩, hm, rfl⟩
      · rintro ⟨_, u, hu, _, rfl⟩
        exact (Finset.mem_filter.mp hu).2.2

end McKinsey.ClusterSize
