module

public import McKinsey.ClusterMap
public import McKinsey.ClusterMark
public import McKinsey.ClusterSelectors
public import McKinsey.Encoding

/-! Exact definable fibers of the bounded morphism to every finite cluster
countermodel, with all describing formulas of modal depth at most three. -/

@[expose] public section
namespace McKinsey.ClusterSize
open Formula
noncomputable section
open Classical

variable {n q b d : ℕ} {T : Finset (Fin n)} {A : Finset (Fin b)}
  {extra : Fin n → Fin (q+1)} {capacity : Fin b → Fin (d+1)}

/-- Color the vertices of the source by the selector row at their endpoints. -/
def clusterColor (m : ℕ) (r : World b d A capacity) (V : ℕ → World n q T extra → Prop) (u : Fin n) :=
  select m r (fun p => V p (sourceEndpoint u))

theorem clusterColor_onehot (m : ℕ) (r : World b d A capacity) (V : ℕ → World n q T extra → Prop)
    (u : Fin n) {i : Fin b} (hi : i ∈ r.vertices) (h : ∀ j : Fin b, V (m+j.val) (sourceEndpoint u) ↔ j=i) :
    clusterColor m r V u = i := select_onehot m r _ hi h

theorem sat_clusterP (m : ℕ) (r : World b d A capacity) (V : ℕ → World n q T extra → Prop)
    (z : World n q T extra) (i : Fin b) : orderSat V z (clusterP m r i) ↔
      ∃ u ∈ z.vertices, clusterColor m r V u = i := by
  rw [clusterP, ord_dia]
  constructor
  · rintro ⟨y, hzy, hb⟩
    obtain ⟨u, hu⟩ := y.nonempty
    exact ⟨u, hzy.1 hu, (sat_selectorCell ..).mp (hb (sourceEndpoint u) ((le_sourceEndpoint_iff ..).mpr hu))⟩
  · rintro ⟨u, hu, hc⟩
    exact ⟨sourceEndpoint u, (le_sourceEndpoint_iff ..).mpr hu,
      fun t ht => sourceEndpoint_only ht ▸ (sat_selectorCell ..).mpr hc⟩

theorem sat_clusterD (m : ℕ) (r : World b d A capacity) (V : ℕ → World n q T extra → Prop)
    (z : World n q T extra) (i : Fin b) : orderSat V z (clusterD m r i) ↔
      ∀ u ∈ z.vertices, clusterColor m r V u = i := by
  have negSat (F : Formula) : orderSat V z F.neg ↔ ¬orderSat V z F := Iff.rfl
  simp only [clusterD, ord_conj, ord_all, negSat, sat_clusterP, Finset.mem_erase]
  constructor
  · rintro ⟨_, hall⟩ u hu
    by_contra ne
    exact hall _ ⟨ne, select_mem ..⟩ ⟨u, hu, rfl⟩
  · intro h
    obtain ⟨u, hu⟩ := z.nonempty
    exact ⟨⟨u, hu, h u hu⟩, fun j hj ⟨v, hv, hcol⟩ => hj.1 (hcol.symm.trans (h v hv))⟩

theorem sat_clusterQ {m : ℕ} (hm : 2 ≤ m) (r : World b d A capacity) (V : ℕ → World n q T extra → Prop)
    (z : World n q T extra) (i : Fin b) : orderSat V z (clusterQ m r i) ↔
      ∃ u ∈ z.active, MarkedVertex m V u ∧ clusterColor m r V u = i := by
  simp only [clusterQ, ord_dia, ord_conj, sat_clusterD]
  constructor
  · rintro ⟨y, hzy, hc, hd⟩
    obtain ⟨u, hu, hmu⟩ := detect_marked hm hd
    exact ⟨u, hzy.2 hu, hmu, hc u (y.active_le hu)⟩
  · rintro ⟨u, hu, hmu, hc⟩
    let j : Fin m := ⟨0, by omega⟩
    obtain ⟨w, hv, ha, hj⟩ := hmu.2 j
    exact ⟨w, ⟨hv ▸ Finset.singleton_subset_iff.mpr (z.active_le hu), ha ▸ Finset.singleton_subset_iff.mpr hu⟩,
      fun v h => Finset.mem_singleton.mp (hv ▸ h) ▸ hc, marked_detects hmu hv ha hj⟩

/-- The copy number selected by an atomic row before folding at target capacity. -/
def chosenLabel (m : ℕ) (P : Assignment) : ℕ := if hm : 0<m then (rawLabel hm P).val else 0

def clusterMap (m : ℕ) (r : World b d A capacity) (V : ℕ → World n q T extra → Prop) :=
  mapWorld r (clusterColor m r V) (MarkedVertex m V) (fun z => chosenLabel m (fun p => V p z))

theorem clusterMap_range (m : ℕ) (r : World b d A capacity) (V : ℕ → World n q T extra → Prop)
    (z : World n q T extra) : r ≤ clusterMap m r V z := mapWorld_range (fun _ => select_mem ..) z

theorem clusterMap_forth (m : ℕ) (r : World b d A capacity) (V : ℕ → World n q T extra → Prop)
    {z y : World n q T extra} (h : z ≤ y) : clusterMap m r V z ≤ clusterMap m r V y := mapWorld_forth h

theorem clusterMap_back {m : ℕ} (hm : 2 ≤ m) (r : World b d A capacity)
    (hcap : ∀ i ∈ r.active, (capacity i).val < m) (V : ℕ → World n q T extra → Prop)
    {z : World n q T extra} {t : World b d A capacity} (h : clusterMap m r V z ≤ t) :
    ∃ y, z ≤ y ∧ clusterMap m r V y = t := by
  apply mapWorld_back (r := r) (c := clusterColor m r V) (mark := MarkedVertex m V)
    (label := fun z => chosenLabel m (fun p => V p z)) _ h
  intro u _ hmark hu j hj
  let k : Fin m := ⟨j, lt_of_le_of_lt hj (hcap _ hu)⟩
  obtain ⟨w, hv, ha, hcell⟩ := hmark.2 k
  have hp : 0 < m := by omega
  exact ⟨w, hv, ha, by simp [chosenLabel, hp, rawLabel_of_cell hp hcell, k]⟩

/-- Propositional test for the copy index after surplus labels are folded to zero. -/
def copyFiber (m cap j : ℕ) : Formula :=
  if hm : 0<m then anyOf (Finset.univ.filter (fun i : Fin m => (if i.val ≤ cap then i.val else 0) = j))
    (labelCell hm) else top

private theorem copyFiber_truth {α : Type*} [LE α] {m : ℕ} (hm : 0<m) (V : ℕ → α → Prop) (z : α)
    (cap j : ℕ) : orderSat V z (copyFiber m cap j) ↔
      (if chosenLabel m (fun p => V p z) ≤ cap then chosenLabel m (fun p => V p z) else 0) = j := by
  simp [copyFiber, hm, ord_any, labelCell_truth, chosenLabel]

private theorem copyFiber_eval {m : ℕ} (hm : 0<m) (Γ : Logic) (a : Assignment) (cap j : ℕ) :
    eval Γ a (copyFiber m cap j) ↔ (if chosenLabel m a ≤ cap then chosenLabel m a else 0) = j := by
  simp [copyFiber, hm, labelCell_eval, chosenLabel]

/-- The inverse image of the given target world. -/
def clusterFiber (m : ℕ) (r t : World b d A capacity) : Formula :=
  conj (allOf r.vertices fun i => signed (i ∈ t.vertices) (clusterP m r i))
    (conj (allOf r.active fun i => signed (i ∈ t.active) (clusterQ m r i))
      (allOf (Finset.univ.filter fun i => t.vertices = {i} ∧ t.active = {i})
        fun i => copyFiber m (capacity i).val t.copy.val))

private theorem ord_signed {α : Type*} [LE α] (V : ℕ → α → Prop) (z : α) (p : Prop) (F : Formula) :
    orderSat V z (signed p F) ↔ (p ↔ orderSat V z F) := by
  by_cases h : p <;> simp [signed, h, neg, orderSat]

private theorem eval_sign (Γ : Logic) (a : Assignment) (p : Prop) (F : Formula) :
    eval Γ a (signed p F) ↔ (p ↔ eval Γ a F) := by
  by_cases h : p <;> simp [signed, h]

theorem sat_clusterFiber {m : ℕ} (hm : 2 ≤ m) (r : World b d A capacity)
    (V : ℕ → World n q T extra → Prop) (z : World n q T extra) (t : World b d A capacity) (ht : r ≤ t) :
    orderSat V z (clusterFiber m r t) ↔ clusterMap m r V z = t := by
  have hp : 0 < m := by omega
  simp only [clusterFiber, ord_conj, ord_all, ord_signed, sat_clusterP, sat_clusterQ hm,
    Finset.mem_filter, Finset.mem_univ, true_and, copyFiber_truth hp, clusterMap, mapWorld_eq_iff]
  constructor
  · rintro ⟨hy, ha, hc⟩
    refine ⟨fun i => ?_, fun i => ?_, fun i hv hh => hc i ⟨hv, hh⟩⟩
    · by_cases hi : i ∈ r.vertices
      · exact hy i hi
      · exact ⟨fun h => (hi (ht.1 h)).elim, fun ⟨u, _, he⟩ => (hi (he ▸ select_mem ..)).elim⟩
    · exact ⟨fun h => ⟨ht.2 h, (ha i (ht.2 h)).mp h⟩, fun h => (ha i h.1).mpr h.2⟩
  · rintro ⟨hy, ha, hc⟩
    exact ⟨fun i _ => hy i, fun i hi => by simpa [hi] using ha i, fun i hs => hc i hs.1 hs.2⟩

private theorem copyFiber_depth (m cap j : ℕ) : (copyFiber m cap j).depth ≤ 0 := by
  unfold copyFiber
  split
  · exact depth_anyOf_le fun i _ => (labelCell_depth _ i).le
  · simp

theorem depth_clusterFiber (m : ℕ) (r t : World b d A capacity) : (clusterFiber m r t).depth ≤ 3 := by
  have signedDepth (p : Prop) (F : Formula) : (signed p F).depth = F.depth := by
    by_cases h : p <;> simp [signed, h]
  have hP (i) : (clusterP m r i).depth ≤ 2 := by
    have := selectorCell_depth m r i
    simp only [clusterP, depth_dia, depth]
    omega
  have hD (i) : (clusterD m r i).depth ≤ 2 := by
    simp only [clusterD, depth_conj, max_le_iff]
    exact ⟨hP i, depth_allOf_le fun j _ => by simpa using hP j⟩
  have hQ (i) : (clusterQ m r i).depth ≤ 3 := by
    simp only [clusterQ, depth_dia, depth_conj]
    have := hD i
    have := detector_depth m
    omega
  simp only [clusterFiber, depth_conj, max_le_iff]
  refine ⟨depth_allOf_le (fun i _ => ?_), depth_allOf_le (fun i _ => ?_), depth_allOf_le (fun i _ => ?_)⟩
  · rw [signedDepth]; exact (hP i).trans (by decide)
  · rw [signedDepth]; exact hQ i
  · exact (copyFiber_depth ..).trans (by decide)

def clusterRootAssignment (r : World b d A capacity) : Assignment := fun p => p = r.copy.val

theorem eval_clusterRootFiber {m : ℕ} (hm : 2 ≤ m) (r : World b d A capacity)
    (hcap : ∀ i ∈ r.active, (capacity i).val < m) (Γ : Logic)
    (hP : ∀ i ∈ r.vertices, eval Γ (clusterRootAssignment r) (clusterP m r i))
    (hQ : ∀ i ∈ r.active, eval Γ (clusterRootAssignment r) (clusterQ m r i)) :
    eval Γ (clusterRootAssignment r) (clusterFiber m r r) := by
  have hp : 0 < m := by omega
  simp only [clusterFiber, eval_conj, eval_allOf, eval_sign, Finset.mem_filter, Finset.mem_univ,
    true_and, copyFiber_eval hp]
  refine ⟨fun i hi => iff_of_true hi (hP i hi), fun i hi => iff_of_true hi (hQ i hi), ?_⟩
  rintro i ⟨hv, ha⟩
  have hci : r.copy.val ≤ (capacity i).val := by
    by_cases hz : r.copy.val = 0
    · simp [hz]
    · obtain ⟨j, hY, _, hj⟩ := r.copy_ok hz
      have he : i = j := Finset.singleton_injective (hv.symm.trans hY)
      exact he ▸ hj
  have hi : i ∈ r.active := by simp [ha]
  let j : Fin m := ⟨r.copy.val, lt_of_le_of_lt hci (hcap i hi)⟩
  have hraw : rawLabel hp (clusterRootAssignment r) = j := rawLabel_onehot hp j
  simp [chosenLabel, hp, hraw, j, hci]

end
end McKinsey.ClusterSize
