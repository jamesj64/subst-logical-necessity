module

public import McKinsey.EdgeClusterFrame

/-! Finite hypergraphs with nonempty edges of bounded rank and arbitrarily
many copies at each elementary edge. Natural numbers are vertex names.
The parameter `cap e` counts copies in excess of the two required by the
detector. A generated cone is therefore a finite frame. -/

@[expose] public section
namespace McKinsey.Hyperedge

abbrev Capacity := Finset ℕ → ℕ

structure World (rank : ℕ) (cap : Capacity) where
  Y : Finset ℕ
  H : Finset (Finset ℕ)
  nonempty : Y.Nonempty
  edges : ∀ e ∈ H, e.Nonempty ∧ e.card ≤ rank ∧ e ⊆ Y
  copy : ℕ
  copy_lt : copy < cap Y + 2
  copy_ok : copy ≠ 0 → H = {Y}
  deriving DecidableEq

variable {rank : ℕ} {cap : Capacity}

theorem world_ext {x y : World rank cap} (hY : x.Y = y.Y) (hH : x.H = y.H)
    (hc : x.copy = y.copy) : x = y := by
  cases x; cases y; congr

instance : Preorder (World rank cap) where
  le x y := y.Y ⊆ x.Y ∧ y.H ⊆ x.H
  le_refl _ := ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
  le_trans _ _ _ h k := ⟨k.1.trans h.1, k.2.trans h.2⟩

abbrev Frame (r : World rank cap) := {t : World rank cap // r ≤ t}

instance (r : World rank cap) : Finite (Frame r) := by
  classical
  let B := r.Y.powerset.sup cap + 2
  let coords (t : Frame r) : ↥r.Y.powerset × ↥r.H.powerset × Fin B :=
    (⟨t.val.Y, Finset.mem_powerset.mpr t.property.1⟩,
     ⟨t.val.H, Finset.mem_powerset.mpr t.property.2⟩,
     ⟨t.val.copy, lt_of_lt_of_le t.val.copy_lt (Nat.add_le_add_right
        (Finset.le_sup (f := cap) (Finset.mem_powerset.mpr t.property.1)) 2)⟩)
  apply Finite.of_injective coords
  intro x y h
  exact Subtype.ext (world_ext (congrArg (fun p => p.1.val) h)
    (congrArg (fun p => p.2.1.val) h) (congrArg (fun p => p.2.2.val) h))

abbrev Model (rank : ℕ) (cap : Capacity) := ℕ → World rank cap → Prop

/-- Validity on finite rank-bounded hyperedge frames, with arbitrary valuations. -/
def H (rank : ℕ) : Logic :=
  {A | ∀ (cap : Capacity) (V : Model rank cap) (z : World rank cap), orderSat V z A}

def endpoint (i : ℕ) : World rank cap :=
  ⟨{i}, ∅, by simp, by simp, 0, by omega, by simp⟩

theorem le_endpoint {z : World rank cap} {i : ℕ} (hi : i ∈ z.Y) : z ≤ endpoint i :=
  ⟨Finset.singleton_subset_iff.mpr hi, Finset.empty_subset _⟩

theorem endpoint_only {z : World rank cap} {i : ℕ} (h : endpoint i ≤ z) : z = endpoint i := by
  have hh := Finset.subset_empty.mp h.2
  refine world_ext (z.nonempty.subset_singleton_iff.mp h.1) hh (by_contra ?_)
  intro hn
  simpa [hh] using z.copy_ok hn

def edgePoint (e : Finset ℕ) (he : e.Nonempty) (hr : e.card ≤ rank)
    (j : Fin (cap e + 2)) : World rank cap :=
  ⟨e, {e}, he, by simpa using And.intro he (And.intro hr (Finset.Subset.rfl : e ⊆ e)),
    j.val, j.isLt, fun _ => rfl⟩

theorem le_edgePoint {z : World rank cap} {e : Finset ℕ} (he : e ∈ z.H)
    (j : Fin (cap e + 2)) : z ≤ edgePoint e (z.edges e he).1 (z.edges e he).2.1 j :=
  ⟨(z.edges e he).2.2, Finset.singleton_subset_iff.mpr he⟩

theorem coords_of_mutual {x y : World rank cap} (h : x ≤ y) (k : y ≤ x) :
    x.Y = y.Y ∧ x.H = y.H :=
  ⟨Finset.Subset.antisymm k.1 h.1, Finset.Subset.antisymm k.2 h.2⟩

theorem edgePoint_return {e : Finset ℕ} {he : e.Nonempty} {hr : e.card ≤ rank}
    {j : Fin (cap e + 2)} {x : World rank cap}
    (h : edgePoint e he hr j ≤ x) (active : x.H.Nonempty) : x ≤ edgePoint e he hr j := by
  have hh : x.H = {e} := active.subset_singleton_iff.mp h.2
  have mem : e ∈ x.H := hh ▸ Finset.mem_singleton_self e
  exact ⟨(x.edges e mem).2.2, Finset.singleton_subset_iff.mpr mem⟩

theorem cone_truth (r : World rank cap) (V : Model rank cap) (A : Formula) (x : Frame r) :
    orderSat (fun p (y : Frame r) => V p y.val) x A ↔ orderSat V x.val A := by
  simpa only [Formula.subst_id] using EdgeCluster.map_subst_truth _ V (Subtype.val : Frame r → World rank cap)
    Formula.atom (fun {_ _} h => h) (fun {z t} ht => ⟨⟨t, z.property.trans ht⟩, ht, rfl⟩)
    (fun _ _ => Iff.rfl) A x

theorem mem_H_iff_frames {A : Formula} : A ∈ H rank ↔
    ∀ (cap : Capacity) (r : World rank cap) (V : ℕ → Frame r → Prop) (x : Frame r),
      orderSat V x A := by
  classical
  constructor
  · intro h cap r V x
    let W : Model rank cap := fun p y => if hy : r ≤ y then V p ⟨y, hy⟩ else False
    have he : (fun p (y : Frame r) => W p y.val) = V := by
      funext p y
      simp [W, y.property]
    exact he ▸ (cone_truth r W A x).mpr (h cap W x.val)
  · intro h cap V z
    exact (cone_truth z V A ⟨z, le_rfl⟩).mp (h ..)

theorem H_subst {A : Formula} (h : A ∈ H rank) (s : ℕ → Formula) : A.subst s ∈ H rank := by
  intro cap V z
  let W : Model rank cap := fun p y => orderSat V y (s p)
  exact (EdgeCluster.map_subst_truth V W id s (fun {_ _} k => k) (fun {_ _} k => ⟨_, k, rfl⟩)
    (fun _ _ => Iff.rfl) A z).mpr (h cap W z)

theorem eval_dia_H (a : Assignment) (A : Formula) :
    eval (H rank) a A.dia ↔ ∃ (cap : Capacity) (V : Model rank cap) (z : World rank cap), orderSat V z A := by
  classical
  change (¬∀ (cap : Capacity) (V : Model rank cap) (z : World rank cap), ¬orderSat V z A) ↔ _
  simp

end McKinsey.Hyperedge
