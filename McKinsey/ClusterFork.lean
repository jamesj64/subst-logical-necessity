module

public import McKinsey.ClusterSize
public import McKinsey.StrictLower

/-! A point seeing two opposite permanent colors cannot lie in a proper
cluster, independently of the finite multiplicities of the frame. -/

@[expose] public section
namespace McKinsey.ClusterSize
open Formula

variable {n q : ℕ} {T : Finset (Fin n)} {extra : Fin n → Fin (q + 1)}

private theorem branching_rigid {x y : World n q T extra} (V : ℕ → World n q T extra → Prop)
    (p : Formula) (hx : orderSat V x (twoEndpointColors p)) (hxy : x ≤ y) (hyx : y ≤ x) : x = y := by
  have sameV := Finset.Subset.antisymm hyx.1 hxy.1
  have sameA := Finset.Subset.antisymm hyx.2 hxy.2
  have many (i : Fin n) (one : x.vertices = {i}) : False := by
    let tip : World n q T extra := ⟨{i}, ∅, by simp, Finset.empty_subset _, Finset.empty_subset _, 0, by simp⟩
    have seesTip (s : World n q T extra) (hs : x ≤ s) : s ≤ tip := by
      have only : s.vertices = {i} := s.nonempty.subset_singleton_iff.mp (one ▸ hs.1)
      exact ⟨by simp [tip, only], Finset.empty_subset _⟩
    obtain ⟨hp, hn⟩ := (ord_conj ..).mp hx
    obtain ⟨u, hu, hp⟩ := (ord_dia ..).mp hp
    obtain ⟨v, hv, hn⟩ := (ord_dia ..).mp hn
    exact hn _ (seesTip v hv) (hp _ (seesTip u hu))
  have zero (s : World n q T extra) (hs : x.vertices = s.vertices) : s.copy.val = 0 := by
    by_contra hn
    obtain ⟨i, hI, _, _⟩ := s.copy_ok hn
    exact many i (hs.trans hI)
  exact world_ext sameV sameA (Fin.ext ((zero x rfl).trans (zero y sameV).symm))

/-- The guarded two-cell detector is false throughout every finite stage
and the limit, since its deepest branching witness would have to alternate
within a single cluster. -/
theorem branchingCycle_neg_mem_omegaStage (p l : Formula) : (branchingCycle p l).neg ∈ omegaStage := by
  classical
  intro n q T extra V z h
  obtain ⟨hc, boxes⟩ := (ord_conj ..).mp h
  obtain ⟨down, up⟩ := (ord_conj ..).mp boxes
  let s : Set (World n q T extra) := {w | z ≤ w ∧ orderSat V w (twoEndpointColors p)}
  obtain ⟨x, hx⟩ := (Set.toFinite s).exists_maximal (show s.Nonempty from ⟨z, le_rfl, hc⟩)
  obtain ⟨hzx, hCx⟩ := hx.1
  have fixed (y : World n q T extra) (hxy : x ≤ y) (hCy : orderSat V y (twoEndpointColors p)) : x = y :=
    branching_rigid V p hCx hxy (hx.2 (show y ∈ s from ⟨hzx.trans hxy, hCy⟩) hxy)
  by_cases hl : orderSat V x l
  · obtain ⟨y, hxy, hno⟩ := (ord_dia ..).mp (down x hzx ((ord_conj ..).mpr ⟨hCx, hl⟩))
    obtain ⟨hCy, hn⟩ := (ord_conj ..).mp hno
    exact hn (fixed y hxy hCy ▸ hl)
  · obtain ⟨y, hxy, hyes⟩ := (ord_dia ..).mp (up x hzx ((ord_conj ..).mpr ⟨hCx, hl⟩))
    obtain ⟨hCy, ht⟩ := (ord_conj ..).mp hyes
    exact hl (fixed y hxy hCy ▸ ht)

theorem omegaStage_not_subset_S4MPlus : ¬omegaStage ⊆ S4MPlus :=
  fun incl => SplitFork.branchingCycle_neg_not_mem_S4MPlus
    (incl (branchingCycle_neg_mem_omegaStage (atom 0) (atom 1)))

end McKinsey.ClusterSize
