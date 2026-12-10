module

public import McKinsey.EdgeClusterDepthDetector

/-! The bounded morphism and depth-three fibers for the certified edge
detector. As with the original detector, an ordinary successor retains all
eligible vertices and edges; a two-copy successor uses one representing
source edge to supply the requested bit. -/

@[expose] public section
namespace McKinsey.EdgeCluster.DepthThree
open Formula
open ClusterSize (ord_conj)
noncomputable section
open Classical

def mappedEdges (r : World) (V : Model) (H : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  r.H.filter fun e => ∃ h ∈ H, Represents r V h e

theorem mem_mappedEdges {r : World} {V : Model} {H : Finset (Finset ℕ)} {e : Finset ℕ} :
    e ∈ mappedEdges r V H ↔ e ∈ r.H ∧ ∃ h ∈ H, Represents r V h e :=
  Finset.mem_filter

private theorem unique_edge {r : World} {V : Model} {h e f : Finset ℕ}
    (he : e ∈ r.H) (hf : f ∈ r.H) (pe : Represents r V h e) (pf : Represents r V h f) : e = f :=
  (represented_colors he pe).symm.trans (represented_colors hf pf)

private theorem mappedEdges_singleton {r : World} {V : Model} {h e : Finset ℕ}
    (he : e ∈ r.H) (rep : Represents r V h e) : mappedEdges r V {h} = {e} := by
  ext f
  simp only [mem_mappedEdges, Finset.mem_singleton, exists_eq_left]
  exact ⟨fun ⟨hf, pf⟩ => unique_edge hf he pf rep, fun eq => eq ▸ ⟨he, rep⟩⟩

def encodedMap (r : World) (V : Model) (z : World) : World :=
  let I := z.Y.image (color r V)
  let J := mappedEdges r V z.H
  { Y := I, H := J, nonempty := z.nonempty.image _
    edges := by
      intro e he
      obtain ⟨hr, h, hm, rep⟩ := mem_mappedEdges.mp he
      refine ⟨(r.edges _ hr).1, ?_⟩
      rw [← represented_colors hr rep]
      exact Finset.image_subset_image (z.edges _ hm).2
    bit := if J = {I} then decide (V 0 z) else false
    bit_ok := by by_cases d : J = {I} <;> simp [d] }

theorem encodedMap_range (r : World) (V : Model) (z : World) : r ≤ encodedMap r V z :=
  ⟨Finset.image_subset_iff.mpr (fun u _ => color_mem r V u), Finset.filter_subset _ _⟩

theorem encodedMap_forth (r : World) (V : Model) {z y : World} (h : z ≤ y) :
    encodedMap r V z ≤ encodedMap r V y := by
  refine ⟨Finset.image_subset_image h.1, ?_⟩
  intro e he
  obtain ⟨hr, d, hd, rep⟩ := mem_mappedEdges.mp he
  exact mem_mappedEdges.mpr ⟨hr, d, h.2 hd, rep⟩

theorem encodedMap_eq_iff (r : World) (V : Model) (z t : World) :
    encodedMap r V z = t ↔ z.Y.image (color r V) = t.Y ∧ mappedEdges r V z.H = t.H ∧
      (t.H = {t.Y} → (V 0 z ↔ t.bit = true)) := by
  constructor
  · rintro rfl
    refine ⟨rfl, rfl, fun hd => ?_⟩
    change mappedEdges r V z.H = {z.Y.image (color r V)} at hd
    simp [encodedMap, hd]
  · rintro ⟨ey, eh, bit⟩
    apply world_ext ey eh
    change (if mappedEdges r V z.H = {z.Y.image (color r V)} then decide (V 0 z) else false) = t.bit
    rw [ey, eh]
    by_cases hd : t.H = {t.Y}
    · rw [ite_eq_left hd]
      have hb := bit hd
      cases eq : t.bit <;> simpa [eq] using hb
    · exact (ite_eq_right hd).trans (Bool.eq_false_iff.mpr (fun hb => hd (t.bit_ok hb))).symm

theorem encodedMap_back (r : World) (V : Model) {z t : World} (next : encodedMap r V z ≤ t) :
    ∃ y, z ≤ y ∧ encodedMap r V y = t := by
  have hrt := (encodedMap_range r V z).trans next
  by_cases dup : t.H = {t.Y}
  · have hi : t.Y ∈ t.H := dup ▸ Finset.mem_singleton_self _
    obtain ⟨he, h, hh, rep⟩ := mem_mappedEdges.mp (next.2 hi)
    obtain ⟨y, ey, eh, bit⟩ := represented_bits rep t.bit
    refine ⟨y, ⟨ey ▸ (z.edges _ hh).2, eh ▸ Finset.singleton_subset_iff.mpr hh⟩,
      (encodedMap_eq_iff ..).mpr ⟨?_, ?_, fun _ => bit⟩⟩
    · rw [ey, represented_colors he rep]
    · rw [eh, mappedEdges_singleton he rep, dup]
  · let c := color r V
    let Y := z.Y.filter fun u => c u ∈ t.Y
    let H := z.H.filter fun h => ∃ e ∈ t.H, Represents r V h e
    have ey : Y.image c = t.Y := by
      apply Finset.Subset.antisymm (Finset.image_subset_iff.mpr fun _ hu => (Finset.mem_filter.mp hu).2)
      intro i hi
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (next.1 hi)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hu, hi⟩)
    have edges (h) (hh : h ∈ H) : h.card = 2 ∧ h ⊆ Y := by
      obtain ⟨hz, e, he, rep⟩ := Finset.mem_filter.mp hh
      have colors := represented_colors (hrt.2 he) rep
      refine ⟨(z.edges _ hz).1, fun u hu => Finset.mem_filter.mpr ⟨(z.edges _ hz).2 hu, ?_⟩⟩
      exact (t.edges _ he).2 (colors ▸ Finset.mem_image_of_mem _ hu)
    have eh : mappedEdges r V H = t.H := by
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
    let y : World := ⟨Y, H, ne, edges, false, by simp⟩
    exact ⟨y, ⟨Finset.filter_subset _ _, Finset.filter_subset _ _⟩,
      (encodedMap_eq_iff ..).mpr ⟨ey, eh, fun hd => (dup hd).elim⟩⟩

/-- A formula for the entire fiber over a target point. The third conjunct
reads the copy letter only at a duplicated target coordinate. -/
def fiber (r t : World) : Formula :=
  conj (profile r.Y t.Y (vertexTest r)) (conj (profile r.H t.H (edgeTest r))
    (if t.H = {t.Y} then signed (t.bit = true) (atom 0) else top))

private theorem depth_signed (p : Prop) (A : Formula) : (signed p A).depth = A.depth := by
  by_cases h : p <;> simp [signed, h]

private theorem profile_depth_le {α : Type*} (domain chosen : Finset α) (test : α → Formula)
    {n : ℕ} (bound : ∀ i ∈ domain, (test i).depth ≤ n) : (profile domain chosen test).depth ≤ n := by
  unfold profile
  exact depth_allOf_le fun i hi => (depth_signed ..).le.trans (bound i hi)

/-- The endpoint-color tests have depth two, the edge tests depth at most
three, and the optional copy letter has depth zero. -/
theorem fiber_depth_le (r t : World) : (fiber r t).depth ≤ 3 := by
  simp only [fiber, depth_conj, max_le_iff]
  refine ⟨profile_depth_le _ _ _ ?_, profile_depth_le _ _ _ fun e _ => edgeTest_depth_le r e, ?_⟩
  · intro i _
    simp [vertexTest, depth]
  · split <;> simp [depth_signed, depth]

theorem sat_fiber (r : World) (V : Model) (z t : World) (ht : r ≤ t) :
    orderSat V z (fiber r t) ↔ encodedMap r V z = t := by
  have range := encodedMap_range r V z
  have hY := sat_profile (vertexTest r) V z ht.1 range.1 (fun i _ => sat_vertexTest r V z i)
  have hH := sat_profile (edgeTest r) V z ht.2 range.2 (fun e he =>
    (sat_edgeTest r V z e he).trans (mem_mappedEdges.trans (and_iff_right he)).symm)
  rw [encodedMap_eq_iff, fiber, ord_conj, ord_conj, hY, hH]
  apply and_congr_right'
  apply and_congr_right'
  by_cases dup : t.H = {t.Y} <;> cases t.bit <;> simp [dup, signed, top, neg, orderSat]

end
end McKinsey.EdgeCluster.DepthThree
