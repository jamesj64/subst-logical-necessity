module

public import McKinsey.Partition
public import McKinsey.CycleDetector
public import McKinsey.Morphism

/-! Endpoint colors, active-color tests and finite formulas defining the inverse
images of all points of a target cone (Sections 3.2–3.3). -/

@[expose] public section

namespace McKinsey
open Formula
noncomputable section
open Classical

def defaultColor (r : Point) : ℕ := r.nonempty.choose
theorem defaultColor_mem (r : Point) : defaultColor r ∈ r.Y := r.nonempty.choose_spec

def vertexColor (r : Point) (V : Model) (u : ℕ) : ℕ :=
  chooseColor r.Y (defaultColor r) (fun p => V p (endpoint u))

theorem vertexColor_mem (r : Point) (V : Model) (u : ℕ) : vertexColor r V u ∈ r.Y :=
  chooseColor_mem (defaultColor_mem r) _

def colorP (r : Point) (i : ℕ) := dia (box (colorCell r.Y (defaultColor r) i))

def colorD (r : Point) (i : ℕ) :=
  conj (colorP r i) (allOf (r.Y.erase i) (fun j => neg (colorP r j)))

def copyLetter (pol : Bool) : Formula := if pol then atom 0 else neg (atom 0)

/-- Selector letters have indices i+1 for i in r.Y, while zero labels the copies. -/
def guardIndex (r : Point) : ℕ := r.Y.sup id + 2

private theorem selector_lt_guard {r : Point} {j : ℕ} (hj : j ∈ r.Y) :
    j+1 < guardIndex r := by
  have h : j ≤ r.Y.sup id := Finset.le_sup (f := id) hj
  unfold guardIndex
  omega

def colorQ (r : Point) (pol : Bool) (i : ℕ) :=
  dia (conj (colorD r i) (cycleTest (atom (guardIndex r)) (copyLetter pol)))

def modelMark (r : Point) (pol : Bool) (V : Model) :=
  CycleMarked V (atom (guardIndex r)) (copyLetter pol)

private theorem sees_endpoint {z : Point} {u : ℕ} (hu : u ∈ z.Y) :
    Sees z (endpoint u) :=
  ⟨Finset.singleton_subset_iff.mpr hu, Finset.empty_subset _⟩

theorem sat_colorP (r : Point) (V : Model) (z : Point) (i : ℕ) :
    Sat V z (colorP r i) ↔ ∃ u ∈ z.Y, vertexColor r V u = i := by
  rw [colorP, sat_dia]
  constructor
  · rintro ⟨y, hzy, hbox⟩
    obtain ⟨u, hu⟩ := y.nonempty
    exact ⟨u, hzy.1 hu, (sat_colorCell ..).mp (hbox (endpoint u) (sees_endpoint hu))⟩
  · rintro ⟨u, hu, hc⟩
    refine ⟨endpoint u, sees_endpoint hu, fun t ht => ?_⟩
    rw [endpoint_only ht]
    exact (sat_colorCell ..).mpr hc

theorem sat_colorD (r : Point) (V : Model) (z : Point) (i : ℕ) :
    Sat V z (colorD r i) ↔ ∀ u ∈ z.Y, vertexColor r V u = i := by
  simp only [colorD, sat_conj, sat_allOf, sat_neg, sat_colorP, Finset.mem_erase]
  constructor
  · rintro ⟨_, h⟩ u hu
    by_contra ne
    exact h _ ⟨ne, vertexColor_mem r V u⟩ ⟨u, hu, rfl⟩
  · intro h
    obtain ⟨u, hu⟩ := z.nonempty
    refine ⟨⟨u, hu, h u hu⟩, ?_⟩
    rintro j ⟨hne, _⟩ ⟨v, hv, hvj⟩
    exact hne (hvj.symm.trans (h v hv))

theorem sat_colorQ (r : Point) (pol : Bool) (V : Model) (z : Point) (i : ℕ) :
    Sat V z (colorQ r pol i) ↔ ∃ u ∈ z.H, modelMark r pol V u ∧ vertexColor r V u = i := by
  simp only [colorQ, sat_dia, sat_conj, sat_colorD]
  constructor
  · rintro ⟨y, hzy, hcolor, hcycle⟩
    obtain ⟨u, hu, hm⟩ := cycle_detect hcycle
    exact ⟨u, hzy.2 hu, hm, hcolor u (y.active_le hu)⟩
  · rintro ⟨u, hu, hm, hc⟩
    obtain ⟨b, hguard, _⟩ := hm.2 false
    refine ⟨active u b, sees_active_of_mem hu b, ?_, marked_cycle hm hguard⟩
    simpa [active] using hc

def modelBit (pol : Bool) (V : Model) (z : Point) : Bool :=
  decide (Sat V z (copyLetter pol))

def encodedMap (r : Point) (pol : Bool) (V : Model) :=
  colorMap (vertexColor r V) r.H (modelMark r pol V) (modelBit pol V)

theorem encodedMap_range (r : Point) (pol : Bool) (V : Model) (z : Point) :
    Sees r (encodedMap r pol V z) := by
  constructor
  · intro i hi
    obtain ⟨u, _, rfl⟩ := colorMap_mem_vertices.mp hi
    exact vertexColor_mem r V u
  · intro i hi
    exact (colorMap_mem_active.mp hi).1

theorem encodedMap_forth (r : Point) (pol : Bool) (V : Model) {x y : Point} (h : Sees x y) :
    Sees (encodedMap r pol V x) (encodedMap r pol V y) :=
  colorMap_forth _ _ _ _ h

theorem encodedMap_back (r : Point) (pol : Bool) (V : Model) {z t : Point}
    (h : Sees (encodedMap r pol V z) t) : ∃ y, Sees z y ∧ encodedMap r pol V y = t := by
  apply colorMap_back (vertexColor r V) r.H (modelMark r pol V) (modelBit pol V) _ h
  intro u hu b
  obtain ⟨k, _, hk⟩ := hu.2 b
  refine ⟨k, ?_⟩
  cases b <;> simp_all [modelBit]

/-- The exact surjectivity supplied by the back condition: the image of
each generated cone is the entire cone of the image point. -/
theorem encodedMap_cone_image (r pol V z) :
    encodedMap r pol V '' {y | Sees z y} = {t | Sees (encodedMap r pol V z) t} := by
  ext t
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact encodedMap_forth r pol V hy
  · exact encodedMap_back r pol V

/-- A one-world source cannot cover both copies of an active target.
The informal “onto” in Section 3 is valid on the image cone as above. -/
theorem endpoint_cannot_cover_active (f : Point → Point) (i j : ℕ) :
    ¬ ∀ t, Sees (active j false) t → ∃ y, Sees (endpoint i) y ∧ f y = t := by
  intro h
  obtain ⟨x, hx, h₀⟩ := h _ (active_sees_active j false false)
  obtain ⟨y, hy, h₁⟩ := h _ (active_sees_active j false true)
  rw [endpoint_only hx] at h₀
  rw [endpoint_only hy] at h₁
  exact Bool.noConfusion (congrArg Point.bit (h₀.symm.trans h₁))

/-- A literal enforcing agreement with a membership test. -/
def signed (p : Prop) (A : Formula) : Formula := if p then A else neg A

private theorem sat_signed (p : Prop) (V : Model) (z : Point) (A : Formula) :
    Sat V z (signed p A) ↔ (p ↔ Sat V z A) := by
  by_cases h : p <;> simp [signed, h]

private theorem eval_signed (p : Prop) (Γ : Logic) (a : Assignment) (A : Formula) :
    eval Γ a (signed p A) ↔ (p ↔ eval Γ a A) := by
  by_cases h : p <;> simp [signed, h]

def fiber (r : Point) (pol : Bool) (t : Point) : Formula :=
  conj (allOf r.Y (fun i => signed (i ∈ t.Y) (colorP r i)))
    (conj (allOf r.H (fun i => signed (i ∈ t.H) (colorQ r pol i)))
      (if Dup t.Y t.H then signed (t.bit = true) (copyLetter pol) else top))

private theorem copy_test (pol : Bool) (V : Model) (z t : Point) :
    Sat V z (if Dup t.Y t.H then signed (t.bit = true) (copyLetter pol) else top) ↔
      (Dup t.Y t.H → modelBit pol V z = t.bit) := by
  by_cases hd : Dup t.Y t.H <;> cases hb : t.bit <;> simp [hd, sat_signed, modelBit]

theorem sat_fiber (r : Point) (pol : Bool) (V : Model) (z t : Point) (ht : Sees r t) :
    Sat V z (fiber r pol t) ↔ encodedMap r pol V z = t := by
  simp only [fiber, sat_conj, sat_allOf, sat_signed, sat_colorP, sat_colorQ, copy_test,
    encodedMap, colorMap_eq_iff]
  constructor
  · rintro ⟨hy, hh, hb⟩
    refine ⟨fun i => ?_, fun i => ?_, hb⟩
    · by_cases hi : i ∈ r.Y
      · exact hy i hi
      · constructor
        · intro hi'; exact (hi (ht.1 hi')).elim
        · rintro ⟨u, _, rfl⟩; exact (hi (vertexColor_mem r V u)).elim
    · constructor
      · intro hi
        exact ⟨ht.2 hi, (hh i (ht.2 hi)).mp hi⟩
      · rintro ⟨hi, hp⟩
        exact (hh i hi).mpr hp
  · rintro ⟨hy, hh, hb⟩
    exact ⟨fun i _ => hy i, fun i hi => by simpa [hi] using hh i, hb⟩

@[simp] theorem depth_copyLetter (pol : Bool) : (copyLetter pol).depth = 0 := by
  cases pol <;> rfl

theorem depth_colorP (r : Point) (i : ℕ) : (colorP r i).depth = 2 := by
  simp [colorP, depth]

theorem depth_colorD (r : Point) (i : ℕ) : (colorD r i).depth ≤ 2 := by
  simp only [colorD, depth_conj, depth_colorP, max_le_iff, le_refl, true_and]
  exact depth_allOf_le (by simp [depth_colorP])

theorem depth_colorQ (r : Point) (pol : Bool) (i : ℕ) : (colorQ r pol i).depth ≤ 3 := by
  have h := depth_colorD r i
  simp [colorQ, depth_cycleTest, depth]
  omega

private theorem depth_signed (p : Prop) (A : Formula) : (signed p A).depth = A.depth := by
  by_cases h : p <;> simp [signed, h]

theorem depth_fiber_le (r : Point) (pol : Bool) (t : Point) : (fiber r pol t).depth ≤ 3 := by
  simp only [fiber, depth_conj, max_le_iff]
  refine ⟨depth_allOf_le ?_, depth_allOf_le ?_, ?_⟩
  · simp [depth_signed, depth_colorP]
  · intro i _
    simpa [depth_signed] using depth_colorQ r pol i
  · split <;> simp [depth_signed]

/-- Passive targets have no active-color tests in their fibers. -/
theorem depth_passive_fiber_le {r : Point} (hr : r.H = ∅) (pol : Bool) (t : Point) :
    (fiber r pol t).depth ≤ 2 := by
  simp only [fiber, depth_conj, max_le_iff]
  refine ⟨depth_allOf_le ?_, depth_allOf_le ?_, ?_⟩
  · simp [depth_signed, depth_colorP]
  · simp [hr]
  · split <;> simp [depth_signed]

/-- Choose the orientation of the spare letter to agree with the designated root copy. -/
def orient (r : Point) (a : Assignment) : Bool := decide (a 0) == r.bit

private theorem orientation (Γ : Logic) (r : Point) (a : Assignment) :
    eval Γ a (copyLetter (orient r a)) ↔ r.bit = true := by
  cases hb : r.bit <;> by_cases h : a 0 <;> simp [orient, hb, h, copyLetter]

private theorem eval_colorP {r : Point} {i : ℕ} (hi : i ∈ r.Y) (k : Bool) (a : Assignment) :
    eval (theory k) a (colorP r i) := by
  rw [colorP, eval_dia_theory]
  let V : Model := fun p _ => p = i + 1
  refine ⟨V, endpoint 0, Or.inr rfl, fun t _ => ?_⟩
  exact (sat_colorCell ..).mpr (chooseColor_pure hi (by simp [V]))

/-- Each positive active-color test can be realized in the three-point cone
with that endpoint color and the prescribed polarities on the two copies. -/
private theorem eval_colorQ {r : Point} {i : ℕ} (hi : i ∈ r.H) (pol : Bool) (a : Assignment) :
    eval L a (colorQ r pol i) := by
  let V : Model := fun p z =>
    if p = 0 then (z.bit = true ↔ pol = true)
    else if p = guardIndex r then z.H.Nonempty else p = i + 1
  have hq (z : Point) : Sat V z (copyLetter pol) ↔ z.bit = true := by
    cases pol <;> simp [V, copyLetter]
  have hg (z : Point) : Sat V z (atom (guardIndex r)) ↔ z.H.Nonempty := by
    simp [V, guardIndex]
  have hm : modelMark r pol V 0 := by
    refine ⟨by simp [hg, endpoint], fun b => ⟨b, by simp [hg, active], hq _⟩⟩
  have hc : vertexColor r V 0 = i := by
    apply chooseColor_pure (r.active_le hi)
    intro j hj
    simp [V, (selector_lt_guard hj).ne]
  rw [colorQ, eval_dia_theory]
  refine ⟨V, active 0 false, Or.inl rfl, (sat_conj ..).mpr ⟨(sat_colorD ..).mpr ?_, ?_⟩⟩
  · simpa [active] using hc
  · exact marked_cycle hm (by simp [hg, active])

theorem eval_root_fiber (k : Bool) (r : Point) (a : Assignment) (hr : Allowed k r) :
    eval (theory k) a (fiber r (orient r a) r) := by
  simp only [fiber, eval_conj, eval_allOf, eval_signed]
  refine ⟨fun i hi => iff_of_true hi (eval_colorP hi k a), fun i hi => ?_, ?_⟩
  · have hk : k = true := hr.resolve_right (fun h => by simp [h] at hi)
    subst k
    exact iff_of_true hi (eval_colorQ hi _ _)
  · split
    · exact (eval_signed ..).mpr (orientation ..).symm
    · exact eval_top _ _

end
end McKinsey
