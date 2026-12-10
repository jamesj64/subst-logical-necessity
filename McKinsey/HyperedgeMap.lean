module

public import McKinsey.HyperedgeDetector
public import McKinsey.EdgeClusterDetector

/-! The bounded morphism for finite hypergraphs. At an elementary target
coordinate the back lift must use a single representing source edge; an
arbitrary lift of the coordinate does not necessarily have all the copy labels.
The capacities of the source and target frames are independent. -/

@[expose] public section
namespace McKinsey.Hyperedge
open Formula
open ClusterSize (ord_conj ord_all)
open EdgeCluster (profile)
noncomputable section
open Classical

variable {rank sourceRank : ℕ} {S T : Capacity}

def mappedEdges (r : World rank T) (V : ℕ → World sourceRank S → Prop)
    (E : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  r.H.filter fun e => ∃ h ∈ E, Represents r V h e

theorem mem_mappedEdges {r : World rank T} {V : ℕ → World sourceRank S → Prop}
    {E : Finset (Finset ℕ)} {e : Finset ℕ} :
    e ∈ mappedEdges r V E ↔ e ∈ r.H ∧ ∃ h ∈ E, Represents r V h e := Finset.mem_filter

private theorem unique_edge {r : World rank T} {V : ℕ → World sourceRank S → Prop}
    {h e f : Finset ℕ} (he : e ∈ r.H) (hf : f ∈ r.H)
    (pe : Represents r V h e) (pf : Represents r V h f) : e = f :=
  (represented_colors he pe).symm.trans (represented_colors hf pf)

private theorem mappedEdges_singleton {r : World rank T} {V : ℕ → World sourceRank S → Prop}
    {h e : Finset ℕ} (he : e ∈ r.H) (rep : Represents r V h e) :
    mappedEdges r V {h} = {e} := by
  ext f
  simp only [mem_mappedEdges, Finset.mem_singleton, exists_eq_left]
  exact ⟨fun ⟨hf, pf⟩ => unique_edge hf he pf rep, fun eq => eq ▸ ⟨he, rep⟩⟩

def encodedMap (r : World rank T) (V : ℕ → World sourceRank S → Prop) (z : World sourceRank S) :
    World rank T :=
  let I := z.Y.image (color r V)
  let J := mappedEdges r V z.H
  { Y := I, H := J, nonempty := z.nonempty.image _
    edges := by
      intro e he
      obtain ⟨hr, h, hm, rep⟩ := mem_mappedEdges.mp he
      refine ⟨(r.edges _ hr).1, (r.edges _ hr).2.1, ?_⟩
      rw [← represented_colors hr rep]
      exact Finset.image_subset_image (z.edges _ hm).2.2
    copy := if J = {I} then copyCode r V I z else 0
    copy_lt := by
      by_cases d : J = {I}
      · simpa only [ite_eq_left d] using copyCode_lt r V I z
      · simp [d]
    copy_ok := by by_cases d : J = {I} <;> simp [d] }

theorem encodedMap_range (r : World rank T) (V : ℕ → World sourceRank S → Prop) (z : World sourceRank S) :
    r ≤ encodedMap r V z :=
  ⟨Finset.image_subset_iff.mpr (fun u _ => color_mem r V u), Finset.filter_subset _ _⟩

theorem encodedMap_forth (r : World rank T) (V : ℕ → World sourceRank S → Prop)
    {z y : World sourceRank S} (h : z ≤ y) : encodedMap r V z ≤ encodedMap r V y := by
  refine ⟨Finset.image_subset_image h.1, ?_⟩
  intro e he
  obtain ⟨hr, d, hd, rep⟩ := mem_mappedEdges.mp he
  exact mem_mappedEdges.mpr ⟨hr, d, h.2 hd, rep⟩

theorem encodedMap_eq_iff (r : World rank T) (V : ℕ → World sourceRank S → Prop)
    (z : World sourceRank S) (t : World rank T) :
    encodedMap r V z = t ↔ z.Y.image (color r V) = t.Y ∧ mappedEdges r V z.H = t.H ∧
      (t.H = {t.Y} → copyCode r V t.Y z = t.copy) := by
  constructor
  · rintro rfl
    refine ⟨rfl, rfl, fun hd => ?_⟩
    change mappedEdges r V z.H = {z.Y.image (color r V)} at hd
    simp [encodedMap, hd]
  · rintro ⟨ey, eh, lab⟩
    apply world_ext ey eh
    change (if mappedEdges r V z.H = {z.Y.image (color r V)} then
              copyCode r V (z.Y.image (color r V)) z else 0) = t.copy
    rw [ey, eh]
    by_cases hd : t.H = {t.Y}
    · simpa [hd] using lab hd
    · have zero : t.copy = 0 := Classical.byContradiction fun hn => hd (t.copy_ok hn)
      simp [hd, zero]

/-- The ordinary-coordinate lift restricts to all usable source vertices
and representing edges. The elementary lift instead uses a representing
edge whose guarded copies supply every target label. -/
theorem encodedMap_back (r : World rank T) (V : ℕ → World sourceRank S → Prop)
    {z : World sourceRank S} {t : World rank T} (next : encodedMap r V z ≤ t) :
    ∃ y, z ≤ y ∧ encodedMap r V y = t := by
  have hrt := (encodedMap_range r V z).trans next
  by_cases dup : t.H = {t.Y}
  · have hi : t.Y ∈ t.H := dup ▸ Finset.mem_singleton_self _
    obtain ⟨he, h, hh, rep⟩ := mem_mappedEdges.mp (next.2 hi)
    obtain ⟨y, ey, eh, label⟩ := represented_labels rep ⟨t.copy, t.copy_lt⟩
    refine ⟨y, ⟨ey ▸ (z.edges _ hh).2.2, eh ▸ Finset.singleton_subset_iff.mpr hh⟩,
      (encodedMap_eq_iff ..).mpr ⟨?_, ?_, fun _ => label⟩⟩
    · rw [ey, represented_colors he rep]
    · rw [eh, mappedEdges_singleton he rep, dup]
  · let c := color r V
    let Y := z.Y.filter fun u => c u ∈ t.Y
    let E := z.H.filter fun h => ∃ e ∈ t.H, Represents r V h e
    have ey : Y.image c = t.Y := by
      apply Finset.Subset.antisymm (Finset.image_subset_iff.mpr fun _ hu => (Finset.mem_filter.mp hu).2)
      intro i hi
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (next.1 hi)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hu, hi⟩)
    have edges (h) (hh : h ∈ E) : h.Nonempty ∧ h.card ≤ sourceRank ∧ h ⊆ Y := by
      obtain ⟨hz, e, he, rep⟩ := Finset.mem_filter.mp hh
      have colors := represented_colors (hrt.2 he) rep
      refine ⟨(z.edges _ hz).1, (z.edges _ hz).2.1,
        fun u hu => Finset.mem_filter.mpr ⟨(z.edges _ hz).2.2 hu, ?_⟩⟩
      exact (t.edges _ he).2.2 (colors ▸ Finset.mem_image_of_mem _ hu)
    have eh : mappedEdges r V E = t.H := by
      ext e
      constructor
      · intro he
        obtain ⟨hr, h, hh, pe⟩ := mem_mappedEdges.mp he
        obtain ⟨_, f, hf, pf⟩ := Finset.mem_filter.mp hh
        exact unique_edge hr (hrt.2 hf) pe pf ▸ hf
      · intro he
        obtain ⟨hr, h, hh, rep⟩ := mem_mappedEdges.mp (next.2 he)
        exact mem_mappedEdges.mpr ⟨hr, h, Finset.mem_filter.mpr ⟨hh, e, he, rep⟩, rep⟩
    have ne : Y.Nonempty := Finset.image_nonempty.mp (ey ▸ t.nonempty)
    let y : World sourceRank S := ⟨Y, E, ne, edges, 0, by omega, by simp⟩
    exact ⟨y, ⟨Finset.filter_subset _ _, Finset.filter_subset _ _⟩,
      (encodedMap_eq_iff ..).mpr ⟨ey, eh, fun hd => (dup hd).elim⟩⟩

/-- A source world lies in the fiber of t just when it passes its complete
coordinate profile and, for an elementary coordinate only, its copy label. -/
def fiber (r t : World rank T) : Formula :=
  conj (profile r.Y t.Y (vertexTest r)) (conj (profile r.H t.H (edgeTest r))
    (if t.H = {t.Y} then copyCell r t.Y t.copy else top))

private theorem depth_signed (p : Prop) (A : Formula) : (signed p A).depth = A.depth := by
  by_cases h : p <;> simp [signed, h]

private theorem profile_depth_le {α : Type*} (domain chosen : Finset α) (test : α → Formula)
    {n : ℕ} (bound : ∀ i ∈ domain, (test i).depth ≤ n) : (profile domain chosen test).depth ≤ n := by
  unfold profile
  exact depth_allOf_le fun i hi => (depth_signed ..).le.trans (bound i hi)

theorem fiber_depth_le (r t : World rank T) : (fiber r t).depth ≤ 3 := by
  simp only [fiber, depth_conj, max_le_iff]
  refine ⟨profile_depth_le _ _ _ ?_, profile_depth_le _ _ _ fun e _ => edgeTest_depth_le r e, ?_⟩
  · intro i _
    simp [vertexTest, depth]
  · split <;> simp [copyCell_depth]

private theorem sat_mapProfile {α : Type*} {domain chosen actual : Finset α}
    (test : α → Formula) (V : ℕ → World sourceRank S → Prop) (z : World sourceRank S)
    (hc : chosen ⊆ domain) (ha : actual ⊆ domain)
    (tests : ∀ i ∈ domain, orderSat V z (test i) ↔ i ∈ actual) :
    orderSat V z (profile domain chosen test) ↔ actual = chosen := by
  rw [profile, ord_all]
  have lit (i : α) (hi : i ∈ domain) :
      orderSat V z (signed (i ∈ chosen) (test i)) ↔ (i ∈ chosen ↔ i ∈ actual) := by
    by_cases h : i ∈ chosen
    · simpa [signed, h] using tests i hi
    · simp only [signed, h, ↓reduceIte, false_iff]
      exact (tests i hi).not
  constructor
  · intro hall
    exact Finset.Subset.antisymm (fun i hi => ((lit i (ha hi)).mp (hall _ (ha hi))).mpr hi)
      (fun i hi => ((lit i (hc hi)).mp (hall _ (hc hi))).mp hi)
  · rintro rfl i hi
    exact (lit i hi).mpr Iff.rfl

theorem sat_fiber (r : World rank T) (V : ℕ → World sourceRank S → Prop) (z : World sourceRank S)
    (t : World rank T) (ht : r ≤ t) :
    orderSat V z (fiber r t) ↔ encodedMap r V z = t := by
  have range := encodedMap_range r V z
  have hY := sat_mapProfile (vertexTest r) V z ht.1 range.1 (fun i _ => sat_vertexTest r V z i)
  have hH := sat_mapProfile (edgeTest r) V z ht.2 range.2 (fun e he =>
    (sat_edgeTest r V z e he).trans (mem_mappedEdges.trans (and_iff_right he)).symm)
  rw [encodedMap_eq_iff, fiber, ord_conj, ord_conj, hY, hH]
  apply and_congr_right'
  apply and_congr_right'
  by_cases dup : t.H = {t.Y}
  · rw [ite_eq_left dup]
    exact (sat_copyCell r V t.Y z t.copy).trans ⟨fun h _ => h, fun h => h dup⟩
  · simp [dup, top, neg, orderSat]

end
end McKinsey.Hyperedge
