module

public import McKinsey.HyperedgeFrame
public import McKinsey.EdgeClusterIncomparable

/-! A single formula valid in both older bounding logics, but false on a rank-two
hyperedge with three copies.  The three labels are disjoint one-hot cells on
atoms 0, 1 and 2; the endpoint color and guard flag are fresh atoms 3 and 4. -/

@[expose] public section
namespace McKinsey.Hyperedge
open Formula
open ClusterSize (ord_conj ord_dia ord_all)

noncomputable def threeCycle (G : Formula) : Formula :=
  conj G (box (imp G (allOf Finset.univ fun j : Fin 3 => (conj G (ClusterSize.cell j)).dia)))

def splitGuard : Formula := conj (atom 4) (twoEndpointColors (atom 3))

noncomputable def separator : Formula := (threeCycle splitGuard).neg

/-- Take a last reachable guarded coordinate. Every cell is then realized
on that very coordinate, and disjointness gives three different copies. -/
theorem threeCycle_cluster {α : Type*} [Preorder α] [Finite α]
    (V : ℕ → α → Prop) (G : Formula) (z : α) (h : orderSat V z (threeCycle G)) :
    ∃ y, z ≤ y ∧ ∃ f : Fin 3 ↪ α,
      ∀ j, y ≤ f j ∧ f j ≤ y ∧ orderSat V (f j) G := by
  classical
  obtain ⟨hz, push⟩ := (ord_conj ..).mp h
  let S : Set α := {t | z ≤ t ∧ orderSat V t G}
  obtain ⟨y, hy⟩ := (Set.toFinite S).exists_maximal (show S.Nonempty from ⟨z, le_rfl, hz⟩)
  obtain ⟨hzy, gy⟩ := hy.1
  have get (j : Fin 3) := (ord_dia ..).mp ((ord_all ..).mp (push y hzy gy) j (Finset.mem_univ j))
  choose f hf using get
  have hgc (j : Fin 3) := (ord_conj ..).mp (hf j).2
  have inj : Function.Injective f := by
    intro i j he
    by_contra hn
    exact (ClusterSize.ord_cell.mp (hgc j).2).2 i hn (he ▸ (ClusterSize.ord_cell.mp (hgc i).2).1)
  refine ⟨y, hzy, ⟨f, inj⟩, fun j => ⟨(hf j).1, ?_, (hgc j).1⟩⟩
  exact hy.2 (show f j ∈ S from ⟨hzy.trans (hf j).1, (hgc j).1⟩) (hf j).1

theorem separator_mem_K : separator ∈ EdgeCluster.K := by
  apply EdgeCluster.mem_K_iff_frames.mpr
  intro r V z hz
  obtain ⟨_, _, f, hf⟩ := threeCycle_cluster V splitGuard z hz
  have sees (i j : Fin 3) : (f i).val ≤ (f j).val := (hf i).2.1.trans (hf j).1
  apply Fintype.not_injective_of_card_lt (fun i => (f i).val.bit) (by simp)
  intro i j hb
  obtain ⟨ey, eh⟩ := EdgeCluster.coords_of_mutual (sees i j) (sees j i)
  exact f.injective (Subtype.ext (EdgeCluster.world_ext ey eh hb))

/-- A nontrivial copy on a cluster stage has a single endpoint; that
endpoint cannot satisfy both permanent colors. -/
private theorem split_copy_zero {n q : ℕ} {T : Finset (Fin n)} {extra : Fin n → Fin (q+1)}
    {V : ℕ → ClusterSize.World n q T extra → Prop} {x : ClusterSize.World n q T extra}
    (hg : orderSat V x splitGuard) : x.copy.val = 0 := by
  by_contra hn
  obtain ⟨i, one, _, _⟩ := x.copy_ok hn
  have tip (y : ClusterSize.World n q T extra) (hy : x ≤ y) : y ≤ ClusterSize.sourceEndpoint i := by
    have only : y.vertices = {i} := y.nonempty.subset_singleton_iff.mp (one ▸ hy.1)
    exact (ClusterSize.le_sourceEndpoint_iff ..).mpr (only ▸ Finset.mem_singleton_self i)
  obtain ⟨yes, no⟩ := (ord_conj ..).mp ((ord_conj ..).mp hg).2
  obtain ⟨u, hu, hp⟩ := (ord_dia ..).mp yes
  obtain ⟨v, hv, hn⟩ := (ord_dia ..).mp no
  exact hn _ (tip v hv) (hp _ (tip u hu))

theorem separator_mem_omegaStage : separator ∈ ClusterSize.omegaStage := by
  intro n q T extra V z hz
  obtain ⟨_, _, f, hf⟩ := threeCycle_cluster V splitGuard z hz
  have sees (i j : Fin 3) : f i ≤ f j := (hf i).2.1.trans (hf j).1
  have eq : f 0 = f 1 := ClusterSize.world_ext
    (Finset.Subset.antisymm (sees 1 0).1 (sees 0 1).1)
    (Finset.Subset.antisymm (sees 1 0).2 (sees 0 1).2)
    (Fin.ext ((split_copy_zero (hf 0).2.2).trans (split_copy_zero (hf 1).2.2).symm))
  exact (by decide : (0 : Fin 3) ≠ 1) (f.injective eq)

/-- A single binary edge with three mutually accessible copies, colored
oppositely at its endpoints. Only the elementary copies are guarded. -/
theorem separator_not_mem_H_two : separator ∉ H 2 := by
  let cap : Capacity := fun _ => 1
  let e : Finset ℕ := {0, 1}
  have he : e.Nonempty := ⟨0, by decide⟩
  have hr : e.card ≤ 2 := by decide
  let copy (j : Fin 3) : World 2 cap := edgePoint e he hr j
  let V : Model 2 cap := fun p t =>
    if p < 3 then t.copy = p else if p = 3 then t.Y = {0} else t.H.Nonempty
  have g (j : Fin 3) : orderSat V (copy j) splitGuard := by
    refine (ord_conj ..).mpr ⟨?_, (ord_conj ..).mpr ⟨?_, ?_⟩⟩
    · exact (Finset.singleton_nonempty e : (copy j).H.Nonempty)
    · refine (ord_dia ..).mpr ⟨endpoint 0, le_endpoint (by simp [copy, edgePoint, e]), fun t ht => ?_⟩
      rw [endpoint_only ht]
      exact rfl
    · refine (ord_dia ..).mpr ⟨endpoint 1, le_endpoint (by simp [copy, edgePoint, e]), fun t ht => ?_⟩
      rw [endpoint_only ht]
      change ({1} : Finset ℕ) ≠ {0}
      decide
  have cell (j : Fin 3) : orderSat V (copy j) (ClusterSize.cell j) := by
    apply ClusterSize.ord_cell.mpr
    refine ⟨by simp [V, j.isLt, copy, edgePoint], ?_⟩
    intro i hij
    simp only [V, i.isLt, ↓reduceIte, copy, edgePoint]
    exact fun h => hij (Fin.ext h.symm)
  intro valid
  apply valid cap V (copy 0)
  refine (ord_conj ..).mpr ⟨g 0, fun t ht gt => ?_⟩
  have active : t.H.Nonempty := ((ord_conj ..).mp gt).1
  have ret := edgePoint_return ht active
  apply (ord_all ..).mpr
  intro j _
  exact (ord_dia ..).mpr ⟨copy j, ⟨ret.1, ret.2⟩, (ord_conj ..).mpr ⟨g j, cell j⟩⟩

end McKinsey.Hyperedge
