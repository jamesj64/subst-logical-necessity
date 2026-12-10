import McKinsey.HyperedgeArityChain

/-! Independent research: why the entire hyperedge-arity hierarchy misses
stacked proper clusters. No attainability of the new stack class is assumed
or asserted in these separator lemmas. See stacked-singletons.md. -/
namespace McKinsey.StackResearch
open Formula
open ClusterSize (ord_conj ord_dia)
open EdgeCluster (GuardedCluster possible_cycle_iff)
open Hyperedge (World Frame H unboundedH)

def lowGuard := conj (atom 0) (box (atom 1).neg)
def lowCycle := cycleTest lowGuard (atom 2)
def highGuard := conj (atom 1) lowCycle.dia
def highCycle := cycleTest highGuard (atom 2)
def stackSeparator := highCycle.neg

/-- Coordinate x has at least two mutually accessible worlds. -/
def Proper {α : Type*} [Preorder α] (x : α) : Prop :=
  ∃ u v : α, x ≤ u ∧ u ≤ x ∧ x ≤ v ∧ v ≤ x ∧ u ≠ v

theorem marked_proper {α : Type*} [Preorder α] {V : ℕ → α → Prop} {G q : Formula} {x : α}
    (hm : GuardedCluster V G q x) : Proper x := by
  obtain ⟨u, hxu, hux, _, hu⟩ := hm.both true
  obtain ⟨v, hxv, hvx, _, hv⟩ := hm.both false
  exact ⟨u,v,hxu,hux,hxv,hvx,fun e => Bool.noConfusion (hv.mp (e ▸ hu.mpr rfl))⟩

/-- A realized double recurrence forces *strictly* comparable proper clusters. -/
theorem highCycle_forces_stack {α : Type*} [Preorder α] [Finite α]
    (V : ℕ → α → Prop) (z : α) (h : orderSat V z highCycle) :
    ∃ x y : α, z ≤ x ∧ x ≤ y ∧ ¬ y ≤ x ∧ Proper x ∧ Proper y := by
  obtain ⟨x,hzx,hx⟩ := (possible_cycle_iff V z highGuard (atom 2) (Set.toFinite _)).mp
    ((ord_dia ..).mpr ⟨z,le_rfl,h⟩)
  obtain ⟨p,hxp,_,hp,_⟩ := hx.both true
  have pu := (ord_conj ..).mp hp
  obtain ⟨y,hpy,hy⟩ := (possible_cycle_iff V p lowGuard (atom 2) (Set.toFinite _)).mp pu.2
  obtain ⟨l,_,hly,hl,_⟩ := hy.both true
  refine ⟨x,y,hzx,hxp.trans hpy,?_, marked_proper hx, marked_proper hy⟩
  intro hyx
  exact ((ord_conj ..).mp hl).2 p (hly.trans (hyx.trans hxp)) pu.1

private theorem hyper_elementary {n : ℕ} {cap : Hyperedge.Capacity} {r : World n cap}
    {x : Frame r} (h : Proper x) : x.val.H = {x.val.Y} := by
  obtain ⟨u,v,hxu,hux,hxv,hvx,ne⟩ := h
  have a := Hyperedge.coords_of_mutual (show x.val ≤ u.val from hxu) hux
  have b := Hyperedge.coords_of_mutual (show x.val ≤ v.val from hxv) hvx
  by_contra hn
  have cu : u.val.copy = 0 := by
    by_contra k
    exact hn ((a.2.trans (u.val.copy_ok k)).trans (congrArg singleton a.1.symm))
  have cv : v.val.copy = 0 := by
    by_contra k
    exact hn ((b.2.trans (v.val.copy_ok k)).trans (congrArg singleton b.1.symm))
  exact ne (Subtype.ext (Hyperedge.world_ext (a.1.symm.trans b.1) (a.2.symm.trans b.2) (cu.trans cv.symm)))

theorem stackSeparator_mem_H (n : ℕ) : stackSeparator ∈ H n := by
  apply Hyperedge.mem_H_iff_frames.mpr
  intro cap r V z h
  obtain ⟨x,y,_,hxy,hn,hx,hy⟩ := highCycle_forces_stack V z h
  have ex := hyper_elementary hx
  have ey := hyper_elementary hy
  have hxy' : x.val ≤ y.val := hxy
  have mem : y.val.Y ∈ x.val.H := hxy'.2 (ey ▸ Finset.mem_singleton_self _)
  have eq : y.val.Y = x.val.Y := Finset.mem_singleton.mp (ex ▸ mem)
  exact hn (show y.val ≤ x.val from ⟨by rw [eq], by rw [ey,ex,eq]⟩)

theorem stackSeparator_mem_unboundedH : stackSeparator ∈ unboundedH :=
  fun n => stackSeparator_mem_H n

/-- The five worlds: upper twins see lower twins, which see one endpoint. -/
inductive Five | up0 | up1 | lo0 | lo1 | endpoint deriving DecidableEq
def level : Five → ℕ | .up0 | .up1 => 0 | .lo0 | .lo1 => 1 | .endpoint => 2
instance : Preorder Five := Preorder.lift level
def valFive (p : ℕ) (w : Five) : Prop :=
  match p with
  | 0 => level w = 1
  | 1 => level w = 0
  | 2 => w = .up1 ∨ w = .lo1
  | _ => False

private theorem all_five (P : Five → Prop) :
    (∀ x, P x) ↔ P .up0 ∧ P .up1 ∧ P .lo0 ∧ P .lo1 ∧ P .endpoint :=
  ⟨fun h => ⟨h _,h _,h _,h _,h _⟩, fun ⟨a,b,c,d,e⟩ w => by cases w <;> assumption⟩
private theorem le_five (x y : Five) : x ≤ y ↔ level x ≤ level y := Iff.rfl

set_option maxRecDepth 12000 in
theorem stackSeparator_fails_five : ¬ orderSat valFive Five.up0 stackSeparator := by
  simp [stackSeparator, highCycle, highGuard, lowCycle, lowGuard, cycleTest, Formula.conj,
    Formula.dia, Formula.neg, orderSat, all_five, le_five, level, valFive]

end McKinsey.StackResearch

#print axioms McKinsey.StackResearch.stackSeparator_mem_unboundedH
#print axioms McKinsey.StackResearch.stackSeparator_fails_five
