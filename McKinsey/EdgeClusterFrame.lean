module

public import McKinsey.ClusterSize

/-! Finite simple graphs with two copies at the coordinate of a single active edge.
Natural numbers name vertices. A root specifies the whole finite graph, and its
successors specify all nonempty vertex sets with any supported subset of its edges. -/

@[expose] public section
namespace McKinsey.EdgeCluster

structure World where
  Y : Finset ℕ
  H : Finset (Finset ℕ)
  nonempty : Y.Nonempty
  edges : ∀ e ∈ H, e.card = 2 ∧ e ⊆ Y
  bit : Bool
  bit_ok : bit = true → H = {Y}
  deriving DecidableEq

theorem world_ext {x y : World} (hY : x.Y = y.Y) (hH : x.H = y.H)
    (hb : x.bit = y.bit) : x = y := by
  cases x; cases y; congr

instance : Preorder World where
  le x y := y.Y ⊆ x.Y ∧ y.H ⊆ x.H
  le_refl _ := ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
  le_trans _ _ _ h k := ⟨k.1.trans h.1, k.2.trans h.2⟩

/-- The frame on the graph with vertex set r.Y and edge set r.H. -/
abbrev Frame (r : World) := {t : World // r ≤ t}

instance (r : World) : Finite (Frame r) := by
  let coords (t : Frame r) : ↥r.Y.powerset × ↥r.H.powerset × Bool :=
    (⟨t.val.Y, Finset.mem_powerset.mpr t.property.1⟩,
     ⟨t.val.H, Finset.mem_powerset.mpr t.property.2⟩, t.val.bit)
  apply Finite.of_injective coords
  intro x y h
  exact Subtype.ext (world_ext (congrArg (fun p => p.1.val) h)
    (congrArg (fun p => p.2.1.val) h) (congrArg (fun p => p.2.2) h))

abbrev Model := ℕ → World → Prop

/-- Validity on all graph cones, with arbitrary atomic valuations. -/
def K : Logic := {A | ∀ (V : Model) (z : World), orderSat V z A}

def endpoint (i : ℕ) : World :=
  ⟨{i}, ∅, by simp, by simp, false, by simp⟩

theorem le_endpoint {z : World} {i : ℕ} (hi : i ∈ z.Y) : z ≤ endpoint i :=
  ⟨Finset.singleton_subset_iff.mpr hi, Finset.empty_subset _⟩

theorem endpoint_only {z : World} {i : ℕ} (h : endpoint i ≤ z) : z = endpoint i := by
  have hh := Finset.subset_empty.mp h.2
  refine world_ext (z.nonempty.subset_singleton_iff.mp h.1) hh (Bool.eq_false_iff.mpr ?_)
  intro hb
  simpa [hh] using z.bit_ok hb

def edgePoint (e : Finset ℕ) (he : e.card = 2) (b : Bool) : World :=
  ⟨e, {e}, Finset.card_pos.mp (by omega), by simpa using And.intro he (Finset.Subset.rfl : e ⊆ e),
    b, fun _ => rfl⟩

theorem le_edgePoint {z : World} {e : Finset ℕ} (he : e ∈ z.H) (b : Bool) :
    z ≤ edgePoint e (z.edges e he).1 b :=
  ⟨(z.edges e he).2, Finset.singleton_subset_iff.mpr he⟩

theorem coords_of_mutual {x y : World} (h : x ≤ y) (k : y ≤ x) : x.Y = y.Y ∧ x.H = y.H :=
  ⟨Finset.Subset.antisymm k.1 h.1, Finset.Subset.antisymm k.2 h.2⟩

/-- A successor of an active edge either drops the edge or retains both its vertices. -/
theorem edgePoint_return {e : Finset ℕ} {he : e.card = 2} {b : Bool} {x : World}
    (h : edgePoint e he b ≤ x) (active : x.H.Nonempty) : x ≤ edgePoint e he b := by
  have hh : x.H = {e} := active.subset_singleton_iff.mp h.2
  have mem : e ∈ x.H := hh ▸ Finset.mem_singleton_self e
  exact ⟨(x.edges e mem).2, Finset.singleton_subset_iff.mpr mem⟩

/-- Truth transfer along a map with forth and back, including a simultaneous
substitution when the source formulas define the target atomic valuation. -/
theorem map_subst_truth {α β : Type*} [LE α] [LE β] (V : ℕ → α → Prop) (W : ℕ → β → Prop)
    (f : α → β) (s : ℕ → Formula)
    (forth : ∀ ⦃x y⦄, x ≤ y → f x ≤ f y)
    (back : ∀ ⦃x t⦄, f x ≤ t → ∃ y, x ≤ y ∧ f y = t)
    (atoms : ∀ p x, orderSat V x (s p) ↔ W p (f x)) (A : Formula) (x : α) :
    orderSat V x (A.subst s) ↔ orderSat W (f x) A := by
  induction A generalizing x with
  | atom p => exact atoms p x
  | bot => rfl
  | imp A B ihA ihB => exact imp_congr (ihA x) (ihB x)
  | box A ih =>
    constructor
    · intro hall t ht
      obtain ⟨y, hy, rfl⟩ := back ht
      exact (ih y).mp (hall y hy)
    · exact fun hall y hy => (ih y).mpr (hall _ (forth hy))

private theorem cone_truth (r : World) (V : Model) (A : Formula) (x : Frame r) :
    orderSat (fun p (y : Frame r) => V p y.val) x A ↔ orderSat V x.val A := by
  simpa only [Formula.subst_id] using map_subst_truth _ V (Subtype.val : Frame r → World)
    Formula.atom (fun {_ _} h => h) (fun {z t} ht => ⟨⟨t, z.property.trans ht⟩, ht, rfl⟩)
    (fun _ _ => Iff.rfl) A x

/-- Equivalently, quantify directly over arbitrary models on the finite frames. -/
theorem mem_K_iff_frames {A : Formula} : A ∈ K ↔
    ∀ (r : World) (V : ℕ → Frame r → Prop) (x : Frame r), orderSat V x A := by
  classical
  constructor
  · intro h r V x
    let W : Model := fun p y => if hy : r ≤ y then V p ⟨y, hy⟩ else False
    have he : (fun p (y : Frame r) => W p y.val) = V := by
      funext p y
      simp [W, y.property]
    exact he ▸ (cone_truth r W A x).mpr (h W x.val)
  · intro h V z
    exact (cone_truth z V A ⟨z, le_rfl⟩).mp (h ..)

theorem K_subst {A : Formula} (h : A ∈ K) (s : ℕ → Formula) : A.subst s ∈ K := by
  intro V z
  let W : Model := fun p y => orderSat V y (s p)
  exact (map_subst_truth V W id s (fun {_ _} k => k) (fun {_ _} k => ⟨_, k, rfl⟩)
    (fun _ _ => Iff.rfl) A z).mpr (h W z)

theorem eval_dia_K (a : Assignment) (A : Formula) :
    eval K a A.dia ↔ ∃ (V : Model) (z : World), orderSat V z A := by
  classical
  change (¬∀ (V : Model) (z : World), ¬orderSat V z A) ↔ _
  simp

end McKinsey.EdgeCluster
