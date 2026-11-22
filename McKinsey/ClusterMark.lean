module

public import McKinsey.ClusterSize

/-! The detector, its marked vertices, and the folded copy labels used by
the countermodel encoding for clusters of arbitrary finite size. -/
@[expose] public section

namespace McKinsey.ClusterSize
open Formula
variable {n q : ℕ} {T : Finset (Fin n)} {extra : Fin n → Fin (q+1)}

def sourceEndpoint (u : Fin n) : World n q T extra :=
  ⟨{u}, ∅, by simp, by simp, by simp, 0, by simp⟩

theorem le_sourceEndpoint_iff (z : World n q T extra) (u : Fin n) :
    z ≤ sourceEndpoint u ↔ u ∈ z.vertices := by
  change ({u} ⊆ z.vertices ∧ (∅ : Finset _) ⊆ z.active) ↔ _
  simp

theorem sourceEndpoint_only {x : World n q T extra} {u : Fin n} (h : sourceEndpoint u ≤ x) :
    x = sourceEndpoint u := by
  obtain ⟨i, hi⟩ := x.nonempty
  have hv : x.vertices = {u} := Finset.Subset.antisymm h.1
    (Finset.singleton_subset_iff.mpr (Finset.mem_singleton.mp (h.1 hi) ▸ hi))
  have ha : x.active = ∅ := Finset.subset_empty.mp h.2
  apply world_ext hv ha
  apply Fin.ext
  by_contra hn
  obtain ⟨j, _, hj, _⟩ := x.copy_ok hn
  simp [ha] at hj

def MarkedVertex (m : ℕ) (V : ℕ → World n q T extra → Prop) (u : Fin n) : Prop :=
  ¬orderSat V (sourceEndpoint u) (markedRow m) ∧
    ∀ j : Fin m, ∃ x : World n q T extra,
      x.vertices = {u} ∧ x.active = {u} ∧ orderSat V x (cell j)

theorem detect_marked {m : ℕ} (hm : 2 ≤ m) {V : ℕ → World n q T extra → Prop}
    {z : World n q T extra} (h : orderSat V z (detector m)) :
    ∃ u ∈ z.active, MarkedVertex m V u := by
  classical
  obtain ⟨y, hzy, f, hf⟩ := detector_cluster V z m h
  let j₀ : Fin m := ⟨0, by omega⟩
  let j₁ : Fin m := ⟨1, by omega⟩
  have hne : j₀ ≠ j₁ := by intro he; have := congrArg Fin.val he; simp [j₀, j₁] at this
  have coords (j : Fin m) : (f j).vertices = y.vertices ∧ (f j).active = y.active :=
    ⟨Finset.Subset.antisymm (hf j).1.1 (hf j).2.1.1,
      Finset.Subset.antisymm (hf j).1.2 (hf j).2.1.2⟩
  have hdup : ∃ u, y.vertices = {u} ∧ y.active = {u} := by
    by_contra hd
    have zero (j : Fin m) : (f j).copy.val = 0 := by
      by_contra hn
      obtain ⟨u, hv, ha, _⟩ := (f j).copy_ok hn
      exact hd ⟨u, (coords j).1.symm.trans hv, (coords j).2.symm.trans ha⟩
    apply hne (f.injective (world_ext ((coords _).1.trans (coords _).1.symm)
      ((coords _).2.trans (coords _).2.symm) (Fin.ext ((zero _).trans (zero _).symm))))
  obtain ⟨u, hv, ha⟩ := hdup
  have hu : u ∈ z.active := hzy.2 (ha ▸ Finset.mem_singleton_self _)
  refine ⟨u, hu, ?_, fun j => ⟨f j, (coords j).1.trans hv, (coords j).2.trans ha, (hf j).2.2⟩⟩
  intro he
  have hze := (le_sourceEndpoint_iff z u).mpr (z.active_le hu)
  have get (j : Fin m) : orderSat V (sourceEndpoint u) (cell j) := by
    have hall := (ord_all ..).mp (((ord_conj ..).mp h).2 _ hze he)
    obtain ⟨x, hx, hj⟩ := (ord_dia ..).mp (hall j (Finset.mem_univ _))
    exact sourceEndpoint_only hx ▸ hj
  exact (ord_cell.mp (get j₁)).2 j₀ hne (ord_cell.mp (get j₀)).1

theorem marked_detects {m : ℕ} {V : ℕ → World n q T extra → Prop} {u : Fin n}
    {x : World n q T extra} (h : MarkedVertex m V u) (hv : x.vertices={u}) (ha : x.active={u})
    {j : Fin m} (hc : orderSat V x (cell j)) : orderSat V x (detector m) := by
  classical
  refine (ord_conj ..).mpr ⟨ord_marked.mpr ⟨j, hc⟩, fun y hxy hmark => ?_⟩
  have hyv : y.vertices ⊆ {u} := hv ▸ hxy.1
  have hya : y.active ⊆ {u} := ha ▸ hxy.2
  have hui : u ∈ y.active := by
    by_contra hn
    have he : y.active = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
      hn (Finset.mem_singleton.mp (hya hi) ▸ hi)
    apply h.1
    have hle : sourceEndpoint u ≤ y := ⟨hyv, by rw [he]; exact Finset.Subset.rfl⟩
    exact sourceEndpoint_only hle ▸ hmark
  apply (ord_all ..).mpr
  intro i _
  obtain ⟨t, htV, htA, ht⟩ := h.2 i
  exact (ord_dia ..).mpr ⟨t,
    ⟨htV ▸ Finset.singleton_subset_iff.mpr (y.active_le hui), htA ▸ Finset.singleton_subset_iff.mpr hui⟩, ht⟩

def oneHot {m : ℕ} (P : ℕ → Prop) (j : Fin m) := P j ∧ ∀ i : Fin m, i ≠ j → ¬P i

private theorem oneHot_unique {m : ℕ} {P : ℕ → Prop} {i j : Fin m}
    (hi : oneHot P i) (hj : oneHot P j) : i=j := by
  by_contra hn
  exact hj.2 i hn hi.1

noncomputable def rawLabel {m : ℕ} (hm : 0<m) (P : ℕ → Prop) : Fin m :=
  open Classical in if h : ∃ j : Fin m, oneHot P j then h.choose else ⟨0,hm⟩

private theorem rawLabel_iff {m : ℕ} (hm : 0<m) (P : ℕ → Prop) (j : Fin m) :
    rawLabel hm P = j ↔ oneHot P j ∨ (j.val=0 ∧ ¬∃ i : Fin m, oneHot P i) := by
  classical
  unfold rawLabel
  split
  next h =>
    simp only [h, not_true_eq_false, and_false, or_false]
    exact ⟨fun he => he ▸ h.choose_spec, fun hj => oneHot_unique h.choose_spec hj⟩
  next h =>
    exact ⟨fun he => Or.inr ⟨(congrArg Fin.val he).symm, h⟩, fun hh => hh.elim
      (fun hj => (h ⟨j,hj⟩).elim) (fun hj => Fin.ext hj.1.symm)⟩

theorem rawLabel_of_cell {α : Type*} [LE α] {m : ℕ} (hm : 0<m)
    {V : ℕ → α → Prop} {z : α} {j : Fin m} (h : orderSat V z (cell j)) :
    rawLabel hm (fun p => V p z) = j := (rawLabel_iff ..).mpr (Or.inl (ord_cell.mp h))

theorem rawLabel_onehot {m : ℕ} (hm : 0<m) (j : Fin m) : rawLabel hm (fun p => p=j.val) = j :=
  (rawLabel_iff ..).mpr (Or.inl ⟨rfl, fun _ h he => h (Fin.ext he)⟩)

noncomputable def labelCell {m : ℕ} (_hm : 0<m) (j : Fin m) :=
  if j.val = 0 then disj (cell j) (markedRow m).neg else cell j

theorem labelCell_depth {m : ℕ} (hm : 0<m) (j : Fin m) : (labelCell hm j).depth = 0 := by
  have hc (i : Fin m) : (cell i).depth ≤ 0 := by
    simp only [cell, depth_conj, max_le_iff]
    exact ⟨Nat.le_refl _, depth_allOf_le fun _ _ => by simp [depth]⟩
  have hs : (markedRow m).depth ≤ 0 := depth_anyOf_le fun i _ => hc i
  by_cases hj : j.val=0 <;> simp [labelCell, hj, Nat.eq_zero_of_le_zero (hc j), Nat.eq_zero_of_le_zero hs]

theorem labelCell_truth {α : Type*} [LE α] {m : ℕ} (hm : 0<m)
    (V : ℕ → α → Prop) (z : α) (j : Fin m) :
    orderSat V z (labelCell hm j) ↔ rawLabel hm (fun p => V p z) = j := by
  classical
  rw [rawLabel_iff]
  by_cases hj : j.val=0
  · simp [labelCell, hj, disj, neg, orderSat, ord_cell, ord_marked, oneHot, imp_iff_not_or]
  · simp [labelCell, hj, ord_cell, oneHot]

theorem labelCell_eval {m : ℕ} (hm : 0<m) (Γ : Logic) (a : Assignment) (j : Fin m) :
    eval Γ a (labelCell hm j) ↔ rawLabel hm a = j := by
  classical
  rw [rawLabel_iff]
  have hc (i : Fin m) : eval Γ a (cell i) ↔ oneHot a i := by
    simp only [cell, eval_conj, eval_allOf, eval_atom, eval_neg, Finset.mem_erase,
      Finset.mem_univ, and_true, oneHot]
  have hs : eval Γ a (markedRow m) ↔ ∃ i : Fin m, oneHot a i := by
    simp [markedRow, eval_anyOf, hc]
  by_cases hj : j.val=0 <;> simp [labelCell, hj, hc, hs]

/-- The countermodel for each positive root mark uses one active vertex with
exactly m copies. Letters at or above m are available for its endpoint color. -/
def fixtureExtra (m : ℕ) (_ : Fin 1) : Fin (m+1) := ⟨m-1, by omega⟩

abbrev FixtureWorld (m : ℕ) := World 1 m Finset.univ (fixtureExtra m)

def fixtureCopy {m : ℕ} (j : Fin m) : FixtureWorld m where
  vertices := {0}
  active := {0}
  nonempty := by simp
  active_le := fun _ h => h
  allowed := Finset.subset_univ _
  copy := ⟨j.val, by omega⟩
  copy_ok := fun _ => ⟨0, rfl, rfl, by change j.val ≤ m-1; omega⟩

def fixtureModel (m i p : ℕ) (x : FixtureWorld m) : Prop :=
  p = m+i ∨ (x.active.Nonempty ∧ p = x.copy.val)

theorem fixture_bound {m : ℕ} (hm : 0<m) (u : Fin 1) : (fixtureExtra m u).val < m := by
  change m-1 < m
  omega

theorem fixture_endpoint (m i p : ℕ) (u : Fin 1) :
    fixtureModel m i p (sourceEndpoint u) ↔ p=m+i := by simp [fixtureModel, sourceEndpoint]

theorem fixture_cell {m : ℕ} (i : ℕ) (j : Fin m) :
    orderSat (fixtureModel m i) (fixtureCopy j) (cell j) := by
  refine ord_cell.mpr ⟨Or.inr ⟨by simp [fixtureCopy], rfl⟩, ?_⟩
  rintro t hne (he | ⟨_, he⟩)
  · omega
  · exact hne (Fin.ext he)

theorem fixture_marked {m : ℕ} (i : ℕ) : MarkedVertex m (fixtureModel m i) 0 := by
  refine ⟨?_, fun j => ⟨fixtureCopy j, rfl, rfl, fixture_cell i j⟩⟩
  intro h
  obtain ⟨j, hj⟩ := ord_marked.mp h
  have he := (fixture_endpoint m i j 0).mp (ord_cell.mp hj).1
  omega

theorem fixture_detector {m : ℕ} (_hm : 0<m) (i : ℕ) (j : Fin m) :
    orderSat (fixtureModel m i) (fixtureCopy j) (detector m) :=
  marked_detects (fixture_marked i) rfl rfl (fixture_cell i j)

end McKinsey.ClusterSize
