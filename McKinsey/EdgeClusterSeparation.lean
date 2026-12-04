module

public import McKinsey.EdgeClusterWitness
public import McKinsey.ClusterWitness

/-! The guarded cycle above opposite permanent colors separates external
validity from the intersection of the finite stages. -/

@[expose] public section
namespace McKinsey
namespace EdgeCluster
open Formula
open ClusterSize (ord_conj ord_dia sourceEndpoint le_sourceEndpoint_iff)

/-- Atom zero distinguishes the endpoints, atom one guards the active edge,
and atom two distinguishes its copies. -/
def separatingFormula : Formula :=
  (cycleTest (conj (twoEndpointColors (atom 0)) (atom 1)) (atom 2)).neg

private theorem branching_copy_zero {n q : ℕ} {T : Finset (Fin n)} {extra : Fin n → Fin (q+1)}
    {V : ℕ → ClusterSize.World n q T extra → Prop} {x : ClusterSize.World n q T extra}
    {p : Formula} (hc : orderSat V x (twoEndpointColors p)) : x.copy.val = 0 := by
  by_contra hn
  obtain ⟨i, one, _, _⟩ := x.copy_ok hn
  have tip (y : ClusterSize.World n q T extra) (hy : x ≤ y) : y ≤ sourceEndpoint i := by
    have only : y.vertices = {i} := y.nonempty.subset_singleton_iff.mp (one ▸ hy.1)
    exact (le_sourceEndpoint_iff ..).mpr (only ▸ Finset.mem_singleton_self i)
  obtain ⟨yes, no⟩ := (ord_conj ..).mp hc
  obtain ⟨u, hu, hp⟩ := (ord_dia ..).mp yes
  obtain ⟨v, hv, hnp⟩ := (ord_dia ..).mp no
  exact hnp _ (tip v hv) (hp _ (tip u hu))

theorem separatingFormula_mem_omegaStage : separatingFormula ∈ ClusterSize.omegaStage := by
  intro n q T extra V z h
  let G := conj (twoEndpointColors (atom 0)) (atom 1)
  have possible : orderSat V z (cycleTest G (atom 2)).dia := (ord_dia ..).mpr ⟨z, le_rfl, h⟩
  obtain ⟨x, _, hm⟩ := (possible_cycle_iff V z G (atom 2) (Set.toFinite _)).mp possible
  obtain ⟨u, hxu, hux, gu, qu⟩ := hm.both true
  obtain ⟨v, hxv, hvx, gv, qv⟩ := hm.both false
  have hu := branching_copy_zero ((ord_conj ..).mp gu).1
  have hv := branching_copy_zero ((ord_conj ..).mp gv).1
  have uv := hux.trans hxv
  have vu := hvx.trans hxu
  have eq : u = v := ClusterSize.world_ext (Finset.Subset.antisymm vu.1 uv.1)
    (Finset.Subset.antisymm vu.2 uv.2) (Fin.ext (hu.trans hv.symm))
  exact Bool.noConfusion (qv.mp (eq ▸ qu.mpr rfl))

/-- In the one-edge graph both active copies realize the guarded cycle. -/
theorem separatingFormula_not_mem_K : separatingFormula ∉ K := by
  let e : Finset ℕ := {0, 1}
  have card : e.card = 2 := by decide
  let copy := edgePoint e card
  let V : Model := fun p t => match p with
    | 0 => t.Y = {0}
    | 1 => t.H.Nonempty
    | _ => t.bit = true
  let G := conj (twoEndpointColors (atom 0)) (atom 1)
  have guarded (b : Bool) : orderSat V (copy b) G := by
    refine (ord_conj ..).mpr ⟨(ord_conj ..).mpr ⟨?_, ?_⟩, Finset.singleton_nonempty _⟩
    · refine (ord_dia ..).mpr ⟨endpoint 0, le_endpoint (by simp [copy, edgePoint, e]), fun t ht => ?_⟩
      rw [endpoint_only ht]
      exact rfl
    · refine (ord_dia ..).mpr ⟨endpoint 1, le_endpoint (by simp [copy, edgePoint, e]), fun t ht => ?_⟩
      rw [endpoint_only ht]
      change ({1} : Finset ℕ) ≠ {0}
      decide
  have cycle (b : Bool) : orderSat V (copy b) (cycleTest G (atom 2)) := by
    refine (ord_conj ..).mpr ⟨guarded b, fun t ht hG => ?_⟩
    have ret := edgePoint_return ht (show t.H.Nonempty from ((ord_conj ..).mp hG).2)
    have sees (k : Bool) : t ≤ copy k := ⟨ret.1, ret.2⟩
    exact (ord_conj ..).mpr
      ⟨(ord_dia ..).mpr ⟨_, sees true, (ord_conj ..).mpr ⟨guarded true, rfl⟩⟩,
       (ord_dia ..).mpr ⟨_, sees false, (ord_conj ..).mpr ⟨guarded false, Bool.noConfusion⟩⟩⟩
  exact fun valid => valid V (copy false) (cycle false)

/-- An explicit formula in the limit of the cluster hierarchy and outside
the intersection over all McKinsey valuations. -/
theorem separatingFormula_separates :
    separatingFormula ∈ ClusterSize.omegaStage ∧ separatingFormula ∉ ValM :=
  ⟨separatingFormula_mem_omegaStage,
    fun h => separatingFormula_not_mem_K (external_isGLB_fixed.1 K_fixed h)⟩

end EdgeCluster

/-- External validity lies strictly below the limit of the cluster hierarchy. -/
theorem ValM_ssubset_omegaStage : ValM ⊂ ClusterSize.omegaStage :=
  ⟨ClusterSize.external_bounds.2.1, fun inclusion =>
    EdgeCluster.separatingFormula_separates.2 (inclusion EdgeCluster.separatingFormula_separates.1)⟩

end McKinsey
