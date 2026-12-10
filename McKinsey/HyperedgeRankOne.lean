module

public import McKinsey.HyperedgeInclusions

/-! Nonempty rank-one edges are singletons. Name the root vertices in an
initial segment of the naturals and match the copy multiplicities exactly.
For the reverse inclusion, old singleton coordinates that have only one copy
are bounded-morphic images of two-copy coordinates. -/
@[expose] public section
namespace McKinsey.Hyperedge
noncomputable section
open Classical

private def vName {n : ℕ} : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
private def sName {n : ℕ} : Fin n ↪ Finset ℕ :=
  ⟨fun i => {i.val}, fun _ _ h => Fin.ext (Finset.singleton_inj.mp h)⟩

/-- The old frame counts copies after the first; the new one counts them
after the second. -/
private def ceiling (cap : Capacity) (n : ℕ) : ℕ :=
  (Finset.univ : Finset (Fin n)).sup fun i => cap {i.val} + 1

private theorem le_ceiling (cap : Capacity) {n : ℕ} (i : Fin n) :
    cap {i.val} + 1 ≤ ceiling cap n :=
  Finset.le_sup (f := fun j : Fin n => cap {j.val} + 1) (Finset.mem_univ i)

private def quota (cap : Capacity) (n : ℕ) (i : Fin n) : Fin (ceiling cap n + 1) :=
  ⟨cap {i.val} + 1, Nat.lt_succ_of_le (le_ceiling cap i)⟩

private abbrev Old (cap : Capacity) (n : ℕ) :=
  ClusterSize.World n (ceiling cap n) Finset.univ (quota cap n)

private def fromOld {cap : Capacity} {n : ℕ} (x : Old cap n) : World 1 cap where
  Y := x.vertices.map vName
  H := x.active.map sName
  nonempty := x.nonempty.map
  edges := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp he
    refine ⟨Finset.singleton_nonempty _, ?_, Finset.singleton_subset_iff.mpr ?_⟩
    · exact (Finset.card_singleton i.val).le
    · exact Finset.mem_map_of_mem vName (x.active_le hi)
  copy := x.copy.val
  copy_lt := by
    by_cases h : x.copy.val = 0
    · simp [h]
    · obtain ⟨i, hy, _, hle⟩ := x.copy_ok h
      change x.copy.val ≤ cap {i.val} + 1 at hle
      rw [hy, Finset.map_singleton]
      change x.copy.val < cap {i.val} + 2
      omega
  copy_ok := by
    intro hn
    obtain ⟨i, hy, ha, _⟩ := x.copy_ok hn
    simp only [ha, hy, Finset.map_singleton]
    rfl

private theorem fromOld_sees {cap : Capacity} {n : ℕ} {x y : Old cap n} :
    fromOld x ≤ fromOld y ↔ x ≤ y := by
  change (y.vertices.map vName ⊆ x.vertices.map vName ∧ y.active.map sName ⊆ x.active.map sName) ↔
    y.vertices ⊆ x.vertices ∧ y.active ⊆ x.active
  simp only [Finset.map_subset_map]

private theorem fromOld_bounded {cap : Capacity} {n : ℕ} (x : Old cap n)
    {i : ℕ} (hi : i ∈ (fromOld x).Y) : i < n := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
  exact j.isLt

private theorem rankOne_singleton {cap : Capacity} (w : World 1 cap)
    {e : Finset ℕ} (he : e ∈ w.H) : ∃ i, e = {i} := by
  obtain ⟨hne, hle, _⟩ := w.edges e he
  have hpos := Finset.card_pos.mpr hne
  exact Finset.card_eq_one.mp (by omega)

private theorem fromOld_covers {cap : Capacity} {n : ℕ} (w : World 1 cap)
    (within : ∀ i ∈ w.Y, i < n) : ∃ x : Old cap n, fromOld x = w := by
  let Y := Finset.univ.filter fun i : Fin n => i.val ∈ w.Y
  let S := Finset.univ.filter fun i : Fin n => {i.val} ∈ w.H
  have hy : Y.map vName = w.Y := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      exact (Finset.mem_filter.mp hj).2
    · intro hi
      exact Finset.mem_map.mpr ⟨⟨i, within i hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
  have hs : S.map sName = w.H := by
    ext e
    constructor
    · intro he
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp he
      exact (Finset.mem_filter.mp hj).2
    · intro he
      obtain ⟨i, rfl⟩ := rankOne_singleton w he
      have hi := (w.edges _ he).2.2 (Finset.mem_singleton_self i)
      exact Finset.mem_map.mpr ⟨⟨i, within i hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
  have ne : Y.Nonempty := Finset.map_nonempty.mp (hy ▸ w.nonempty)
  have supp : S ⊆ Y := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (w.edges _ (Finset.mem_filter.mp hi).2).2.2 (Finset.mem_singleton_self _)⟩
  have dup (hn : w.copy ≠ 0) : ∃ i : Fin n, w.Y = {i.val} ∧ w.H = {{i.val}} := by
    have hd := w.copy_ok hn
    obtain ⟨i, he⟩ := rankOne_singleton w (hd ▸ Finset.mem_singleton_self w.Y)
    exact ⟨⟨i, within i (he ▸ Finset.mem_singleton_self i)⟩, he, hd.trans (congrArg (fun v : Finset ℕ => ({v} : Finset (Finset ℕ))) he)⟩
  have bound : w.copy ≤ ceiling cap n := by
    by_cases hz : w.copy = 0
    · simp [hz]
    · obtain ⟨i, he, _⟩ := dup hz
      have lt := w.copy_lt
      rw [he] at lt
      exact le_trans (by omega : w.copy ≤ cap {i.val} + 1) (le_ceiling cap i)
  let x : Old cap n := {
    vertices := Y, active := S, nonempty := ne, active_le := supp, allowed := Finset.subset_univ _
    copy := ⟨w.copy, Nat.lt_succ_of_le bound⟩
    copy_ok := by
      intro hn
      obtain ⟨i, ey, es⟩ := dup hn
      refine ⟨i, Finset.map_injective vName ?_, Finset.map_injective sName ?_, ?_⟩
      · rw [hy, Finset.map_singleton]
        exact ey
      · rw [hs, Finset.map_singleton]
        exact es
      · change w.copy ≤ cap {i.val} + 1
        have lt := w.copy_lt
        rw [ey] at lt
        omega }
  exact ⟨x, world_ext hy hs rfl⟩

private theorem fromOld_back {cap : Capacity} {n : ℕ} {x : Old cap n} {t : World 1 cap}
    (h : fromOld x ≤ t) : ∃ y, x ≤ y ∧ fromOld y = t := by
  obtain ⟨y, eq⟩ := fromOld_covers t fun _ hi => fromOld_bounded x (h.1 hi)
  exact ⟨y, fromOld_sees.mp (eq ▸ h), eq⟩

/-- Each rank-one frame is covered with exactly its original copy counts. -/
theorem omegaStage_subset_H_one : ClusterSize.omegaStage ⊆ H 1 := by
  intro A valid cap V w
  let n := w.Y.sup id + 1
  have within (i : ℕ) (hi : i ∈ w.Y) : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  obtain ⟨x, eq⟩ := fromOld_covers w within
  let U : ℕ → Old cap n → Prop := fun p z => V p (fromOld z)
  have hx := valid n (ceiling cap n) Finset.univ (quota cap n) U x
  have ht := EdgeCluster.map_subst_truth U V fromOld Formula.atom (fun {_ _} h => fromOld_sees.mpr h)
    (fun {_ _} h => fromOld_back h) (fun _ _ => Iff.rfl) A x
  rw [Formula.subst_id] at ht
  exact eq ▸ ht.mp hx

theorem H_one_eq_omegaStage : H 1 = ClusterSize.omegaStage :=
  Set.Subset.antisymm (H_subset_omegaStage (by decide : 1 ≤ 1)) omegaStage_subset_H_one

end
end McKinsey.Hyperedge
