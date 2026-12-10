module

public import McKinsey.HyperedgeFrame
public import McKinsey.EdgeClusterDetector

/-! A different obstruction for every arity. The separator asks for a
guarded two-copy cycle whose copies see all of r+1 mutually exclusive
permanent endpoint colours. No r-edge can have so many colours. -/

@[expose] public section
namespace McKinsey.Hyperedge
open Formula
open ClusterSize (ord_conj ord_all ord_dia)
noncomputable section
open Classical

variable {r s : ℕ} {cap : Capacity}

private def raiseRank (h : r ≤ s) (x : World r cap) : World s cap :=
  { Y := x.Y, H := x.H, nonempty := x.nonempty
    edges := fun e he => ⟨(x.edges e he).1, ((x.edges e he).2.1).trans h, (x.edges e he).2.2⟩
    copy := x.copy, copy_lt := x.copy_lt, copy_ok := x.copy_ok }

private theorem raiseRank_injective (h : r ≤ s) :
    Function.Injective (raiseRank (cap := cap) h) := fun _ _ he =>
  world_ext (congrArg (fun t : World s cap => t.Y) he) (congrArg (fun t : World s cap => t.H) he)
    (congrArg (fun t : World s cap => t.copy) he)

private theorem raiseRank_back (h : r ≤ s) {x : World r cap} {t : World s cap}
    (next : raiseRank h x ≤ t) : ∃ y, x ≤ y ∧ raiseRank h y = t := by
  let y : World r cap :=
    { Y := t.Y, H := t.H, nonempty := t.nonempty
      edges := fun e he => ⟨(t.edges e he).1, (x.edges e (next.2 he)).2.1, (t.edges e he).2.2⟩
      copy := t.copy, copy_lt := t.copy_lt, copy_ok := t.copy_ok }
  exact ⟨y, next, world_ext rfl rfl rfl⟩

/-- Increasing the permitted edge arity can only remove validities. -/
theorem H_antitone : Antitone H := by
  intro r s hrs A hA cap V z
  let W : Model s cap := fun p t => ∃ x : World r cap, raiseRank hrs x = t ∧ V p x
  have atoms (p : ℕ) (x : World r cap) : V p x ↔ W p (raiseRank hrs x) :=
    ⟨fun h => ⟨x, rfl, h⟩, fun ⟨y, he, h⟩ => raiseRank_injective hrs he ▸ h⟩
  have transfer := EdgeCluster.map_subst_truth V W (raiseRank hrs) atom
    (fun {_ _} h => h) (fun {_ _} h => raiseRank_back hrs h) atoms A z
  simpa only [Formula.subst_id] using transfer.mpr (hA cap W _)

def arityColors (r : ℕ) := Finset.range (r + 1)

def arityGuard (r : ℕ) : Formula :=
  conj (atom 0) (allOf (arityColors r) fun i => (colorCell (arityColors r) 0 i).box.dia)

/-- The high-index atom is independent of every endpoint colour selector. -/
def aritySeparator (r : ℕ) : Formula := (cycleTest (arityGuard r) (atom (r+2))).neg

private def readEnd (r : ℕ) (V : Model s cap) (u : ℕ) : ℕ :=
  chooseColor (arityColors r) 0 (fun j => V j (endpoint u))

private theorem end_cell (r : ℕ) (V : Model s cap) (u i : ℕ) :
    orderSat V (endpoint u) (colorCell (arityColors r) 0 i) ↔ readEnd r V u = i := by
  let v := orderSat V (endpoint u)
  have hv : IsClassical v := ⟨id, fun _ _ => Iff.rfl⟩
  exact (congrFun (classical_determined hv) _).to_iff.trans (eval_colorCell ..)

private theorem colors_size (r : ℕ) (V : Model s cap) (z : World s cap)
    (h : orderSat V z (arityGuard r)) : r + 1 ≤ z.Y.card := by
  have all := (ord_all ..).mp ((ord_conj ..).mp h).2
  have sub : arityColors r ⊆ z.Y.image (readEnd r V) := by
    intro i hi
    obtain ⟨w, hzw, boxAt⟩ := (ord_dia ..).mp (all i hi)
    obtain ⟨u, hu⟩ := w.nonempty
    exact Finset.mem_image.mpr ⟨u, hzw.1 hu,
      (end_cell r V u i).mp (boxAt (endpoint u) (le_endpoint hu))⟩
  simpa [arityColors] using (Finset.card_le_card sub).trans Finset.card_image_le

private theorem guarded_pair_elementary (V : Model s cap) (G b : Formula) (x : World s cap)
    (hm : EdgeCluster.GuardedCluster V G b x) : x.H = {x.Y} := by
  by_contra ordinary
  have rigid (y : World s cap) (hxy : x ≤ y) (hyx : y ≤ x) : y = x := by
    obtain ⟨ey, eh⟩ := coords_of_mutual hyx hxy
    have z₁ : y.copy = 0 := Classical.byContradiction fun h => ordinary (ey ▸ eh ▸ y.copy_ok h)
    have z₂ : x.copy = 0 := Classical.byContradiction fun h => ordinary (x.copy_ok h)
    exact world_ext ey eh (z₁.trans z₂.symm)
  obtain ⟨p, hp, hp', _, bp⟩ := hm.both true
  obtain ⟨n, hn, hn', _, bn⟩ := hm.both false
  rw [rigid p hp hp'] at bp
  rw [rigid n hn hn'] at bn
  exact Bool.noConfusion (bn.mp (bp.mpr rfl))

theorem aritySeparator_mem (r : ℕ) : aritySeparator r ∈ H r := by
  intro cap V z cycle
  have fin : (Set.Ici z).Finite := @Set.toFinite _ _ (inferInstance : Finite (Frame z))
  obtain ⟨x, _, cluster⟩ := (EdgeCluster.possible_cycle_iff V z (arityGuard r) (atom (r+2)) fin).mp
    ((ord_dia ..).mpr ⟨z, le_rfl, cycle⟩)
  have dup := guarded_pair_elementary V _ _ x cluster
  have bound := (x.edges x.Y (dup ▸ Finset.mem_singleton_self _)).2.1
  obtain ⟨y, hxy, hyx, gy, _⟩ := cluster.both true
  have size := colors_size r V y gy
  rw [(coords_of_mutual hyx hxy).1] at size
  omega

/-- One full (r+1)-edge, with two copies and distinctly coloured endpoints,
falsifies the separator. -/
theorem aritySeparator_not_mem_succ (r : ℕ) : aritySeparator r ∉ H (r+1) := by
  let E := arityColors r
  let cap : Capacity := fun _ => 0
  have ne : E.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  have bound : E.card ≤ r+1 := by simp [E, arityColors]
  let atCopy (j : Fin 2) : World (r+1) cap := edgePoint E ne bound j
  let V : Model (r+1) cap := fun p z => if p = 0 then z.H.Nonempty
    else if p = r+2 then z.copy = 1 else z.Y = {p-1}
  have bit (z : World (r+1) cap) : V (r+2) z ↔ z.copy = 1 := by simp [V]
  have hasCell (i : ℕ) (hi : i ∈ E) : orderSat V (endpoint i) (colorCell E 0 i) := by
    apply (end_cell r V i i).mpr
    apply chooseColor_pure hi
    intro j hj
    have small : j < r+1 := Finset.mem_range.mp hj
    simp [V, endpoint, eq_comm]
    omega
  have guarded (j : Fin 2) : orderSat V (atCopy j) (arityGuard r) := by
    apply (ord_conj ..).mpr
    refine ⟨?_, (ord_all ..).mpr ?_⟩
    · change V 0 (atCopy j)
      simp [V, atCopy, edgePoint]
    · intro i hi
      apply (ord_dia ..).mpr
      refine ⟨endpoint i, le_endpoint hi, fun t ht => ?_⟩
      rw [endpoint_only ht]
      exact hasCell i hi
  have seesCopy (i j : Fin 2) : atCopy i ≤ atCopy j := ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
  intro valid
  apply valid cap V (atCopy 0)
  apply (ord_conj ..).mpr
  refine ⟨guarded 0, fun y hy gy => ?_⟩
  have g : V 0 y := ((ord_conj ..).mp gy).1
  have act : y.H.Nonempty := by simpa [V] using g
  have back : y ≤ atCopy 0 := edgePoint_return hy act
  apply (ord_conj ..).mpr
  constructor
  · apply (ord_dia ..).mpr
    exact ⟨atCopy 1, back.trans (seesCopy 0 1), (ord_conj ..).mpr ⟨guarded 1, (bit _).mpr rfl⟩⟩
  · apply (ord_dia ..).mpr
    exact ⟨atCopy 0, back, (ord_conj ..).mpr ⟨guarded 0, fun h => Nat.zero_ne_one ((bit _).mp h)⟩⟩

/-- The inclusions are strict at every finite arity. -/
theorem H_succ_strict (r : ℕ) : H (r+1) ⊂ H r :=
  ⟨H_antitone (Nat.le_succ r), fun h =>
    aritySeparator_not_mem_succ r (h (aritySeparator_mem r))⟩

/-- Validity over all finite hypergraphs: the rank parameter is not bounded
globally. A finite hypergraph always has an admissible rank (for example the
number of its vertices). -/
def unboundedH : Logic :=
  {A | ∀ (rank : ℕ) (cap : Capacity) (V : Model rank cap) (z : World rank cap), orderSat V z A}

theorem unboundedH_eq_inter : unboundedH = ⋂ r : ℕ, H (r+1) := by
  ext A
  constructor
  · intro h
    exact Set.mem_iInter.mpr (fun r => h (r+1))
  · intro h r
    exact H_antitone (Nat.le_succ r) (Set.mem_iInter.mp h r)

theorem unboundedH_ssubset (r : ℕ) : unboundedH ⊂ H r :=
  ⟨fun _ h => h r, fun h =>
    aritySeparator_not_mem_succ r (h (aritySeparator_mem r) (r+1))⟩

end
end McKinsey.Hyperedge
