module

public import McKinsey.HyperedgeFrame
public import McKinsey.EdgeClusterFrame

/-! Rank two contains the old simple-graph and singleton-cluster logics'
frame classes up to generated cones and collapse of redundant copies. -/

@[expose] public section

namespace McKinsey.Hyperedge

/-- A generator-preserving embedding need only cover the generated cone
*up to mutual accessibility*. Surplus points in a cluster may be mapped
to any point of its old cluster; embedded points retain their identity,
so arbitrary valuations on the distinct old copies are respected. -/
private theorem validity_of_cover {rank : ℕ} {cap : Capacity} {X : Type*} [Preorder X]
    (f : X → World rank cap) (inj : Function.Injective f)
    (sees : ∀ {x y : X}, f x ≤ f y ↔ x ≤ y)
    (cover : ∀ {x : X} (y : World rank cap), f x ≤ y → ∃ w : X, f w ≤ y ∧ y ≤ f w)
    {A : Formula} (valid : A ∈ H rank) (V : ℕ → X → Prop) (z : X) : orderSat V z A := by
  classical
  let F := Frame (f z)
  let g : F → X := fun y =>
    if h : ∃ w, f w = y.val then h.choose else (cover y.val y.property).choose
  have coords (y : F) : f (g y) ≤ y.val ∧ y.val ≤ f (g y) := by
    dsimp [g]
    split
    next h => rw [h.choose_spec]; exact ⟨le_rfl, le_rfl⟩
    next _ => exact (cover y.val y.property).choose_spec
  have retract (w : X) (y : F) (hy : f w = y.val) : g y = w := by
    have h : ∃ v, f v = y.val := ⟨w, hy⟩
    apply inj
    simp only [g, dite_eq_left h]
    exact h.choose_spec.trans hy.symm
  have forth {x y : F} (h : x ≤ y) : g x ≤ g y :=
    sees.mp ((coords x).1.trans ((show x.val ≤ y.val from h).trans (coords y).2))
  have back {x : F} {w : X} (h : g x ≤ w) : ∃ y : F, x ≤ y ∧ g y = w := by
    have hy : x.val ≤ f w := (coords x).2.trans (sees.mpr h)
    let y : F := ⟨f w, x.property.trans hy⟩
    exact ⟨y, hy, retract w y rfl⟩
  let root : F := ⟨f z, le_rfl⟩
  have truth := EdgeCluster.map_subst_truth (fun p x => V p (g x)) V g Formula.atom
    (fun {_ _} h => forth h) (fun {_ _} h => back h) (fun _ _ => Iff.rfl) A root
  have v : orderSat (fun p x => V p (g x)) root A :=
    (mem_H_iff_frames.mp valid) cap (f z) _ root
  simpa only [retract z root rfl] using truth.mp (by simpa only [Formula.subst_id] using v)

private def graphLift (w : EdgeCluster.World) : World 2 (fun _ => 0) where
  Y := w.Y
  H := w.H
  nonempty := w.nonempty
  edges := by
    intro e he
    obtain ⟨hc, hs⟩ := w.edges e he
    exact ⟨Finset.card_pos.mp (by omega), hc.le, hs⟩
  copy := if w.bit then 1 else 0
  copy_lt := by cases w.bit <;> decide
  copy_ok := by
    intro h
    apply w.bit_ok
    cases b : w.bit <;> simp_all

private theorem graphLift_injective : Function.Injective graphLift := by
  intro x y h
  apply EdgeCluster.world_ext (congrArg World.Y h) (congrArg World.H h)
  have hc := congrArg World.copy h
  cases hx : x.bit <;> cases hy : y.bit <;> simp_all [graphLift]

/-- The two copies on every binary edge are embedded as copy zero and copy one. -/
theorem H_two_subset_K : H 2 ⊆ EdgeCluster.K := by
  intro A h V z
  apply validity_of_cover graphLift graphLift_injective (fun {_ _} => Iff.rfl) _ h V z
  intro x y hxy
  let w : EdgeCluster.World :=
    ⟨y.Y, y.H, y.nonempty, fun e he => ⟨(x.edges e (hxy.2 he)).1, (y.edges e he).2.2⟩,
      false, by simp⟩
  exact ⟨w, ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩, ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩⟩

private def vertexName {n : ℕ} : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩

private def singleName {n : ℕ} : Fin n ↪ Finset ℕ :=
  ⟨fun i => {i.val}, fun _ _ h => Fin.ext (Finset.singleton_inj.mp h)⟩

private theorem map_filter_recover {α β : Type*} [DecidableEq β]
    (e : α ↪ β) (s : Finset α) (t : Finset β) (ht : t ⊆ s.map e) :
    (s.filter (fun x => e x ∈ t)).map e = t := by
  ext b
  constructor
  · intro hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
    exact (Finset.mem_filter.mp ha).2
  · intro hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (ht hb)
    exact Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hb⟩, rfl⟩

private def singleLift {rank n q : ℕ} (hr : 1 ≤ rank) {T : Finset (Fin n)}
    {extra : Fin n → Fin (q+1)} (w : ClusterSize.World n q T extra) :
    World rank (fun _ => q) where
  Y := w.vertices.map vertexName
  H := w.active.map singleName
  nonempty := w.nonempty.map
  edges := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp he
    refine ⟨Finset.singleton_nonempty _, ?_, Finset.singleton_subset_iff.mpr ?_⟩
    · change ({i.val} : Finset ℕ).card ≤ rank
      simpa using hr
    · exact Finset.mem_map_of_mem vertexName (w.active_le hi)
  copy := w.copy.val
  copy_lt := by have := w.copy.isLt; omega
  copy_ok := by
    intro hn
    obtain ⟨i, hv, ha, _⟩ := w.copy_ok hn
    simp only [ha, hv, Finset.map_singleton]; rfl

private theorem singleLift_injective {rank n q : ℕ} (hr : 1 ≤ rank) {T : Finset (Fin n)}
    {extra : Fin n → Fin (q+1)} :
    Function.Injective (@singleLift rank n q hr T extra) := by
  intro x y h
  exact ClusterSize.world_ext (Finset.map_injective _ (congrArg World.Y h))
    (Finset.map_injective _ (congrArg World.H h)) (Fin.ext (congrArg World.copy h))

private theorem singleLift_sees {rank n q : ℕ} (hr : 1 ≤ rank) {T : Finset (Fin n)}
    {extra : Fin n → Fin (q+1)} {x y : ClusterSize.World n q T extra} :
    singleLift hr x ≤ singleLift hr y ↔ x ≤ y := by
  change (y.vertices.map vertexName ⊆ x.vertices.map vertexName ∧
    y.active.map singleName ⊆ x.active.map singleName) ↔ y.vertices ⊆ x.vertices ∧ y.active ⊆ x.active
  simp only [Finset.map_subset_map]

private theorem singleLift_cover {rank n q : ℕ} (hr : 1 ≤ rank) {T : Finset (Fin n)}
    {extra : Fin n → Fin (q+1)} {x : ClusterSize.World n q T extra}
    (y : World rank (fun _ => q)) (hxy : singleLift hr x ≤ y) :
    ∃ w : ClusterSize.World n q T extra, singleLift hr w ≤ y ∧ y ≤ singleLift hr w := by
  let Y := x.vertices.filter fun i => vertexName i ∈ y.Y
  let S := x.active.filter fun i => singleName i ∈ y.H
  have hY : Y.map vertexName = y.Y := map_filter_recover _ _ _ hxy.1
  have hS : S.map singleName = y.H := map_filter_recover _ _ _ hxy.2
  have ne : Y.Nonempty := by
    obtain ⟨u, hu⟩ := y.nonempty
    obtain ⟨i, hi, _⟩ := Finset.mem_map.mp (hY ▸ hu : u ∈ Y.map vertexName)
    exact ⟨i, hi⟩
  have supp : S ⊆ Y := by
    intro i hi
    have ha := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨x.active_le ha.1,
      (y.edges _ ha.2).2.2 (Finset.mem_singleton_self i.val)⟩
  let w : ClusterSize.World n q T extra := ⟨Y, S, ne, supp,
    (Finset.filter_subset _ _).trans x.allowed, 0, by simp⟩
  refine ⟨w, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact hY.ge
  · exact hS.ge
  · exact hY.le
  · exact hS.le

/-- A single-copy active vertex causes no exception: represent every original
copy faithfully and collapse all additional copies of its singleton hyperedge. -/
theorem H_subset_omegaStage {rank : ℕ} (hr : 1 ≤ rank) : H rank ⊆ ClusterSize.omegaStage := by
  intro A h n q T extra V z
  exact validity_of_cover (singleLift hr) (singleLift_injective hr) (singleLift_sees hr)
    (singleLift_cover hr) h V z

theorem H_two_subset_inter : H 2 ⊆ EdgeCluster.K ∩ ClusterSize.omegaStage :=
  fun _ h => ⟨H_two_subset_K h, H_subset_omegaStage (by decide : 1 ≤ 2) h⟩

end McKinsey.Hyperedge
