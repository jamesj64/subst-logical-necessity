module

public import McKinsey.Lower
public import McKinsey.FiniteOrder
public import McKinsey.CycleDetector
public import Mathlib.Data.Fintype.Prod

/-! Separation from S4M+ by splitting the root of a two-endpoint fork.
Every proper cluster of an F(X,T) frame has just one reachable endpoint. -/

@[expose] public section

namespace McKinsey
open Formula

/-- Some accessible endpoint satisfies p and another satisfies its negation. -/
def twoEndpointColors (p : Formula) := conj p.box.dia p.neg.box.dia

/-- A Grzegorczyk instance that can split a cluster only where two endpoint
colors are visible. -/
def branchingGrz (p q : Formula) := (imp (twoEndpointColors p) q).grz

private theorem active_single_color (V : Model) (i : ℕ) (b : Bool) (p : Formula) :
    ¬Sat V (active i b) (twoEndpointColors p) := by
  intro h
  obtain ⟨hp, hn⟩ := (sat_conj ..).mp h
  obtain ⟨y, hy, hpy⟩ := (sat_dia ..).mp hp
  obtain ⟨t, ht, hnt⟩ := (sat_dia ..).mp hn
  have seesTip (s : Point) (hs : Sees (active i b) s) : Sees s (endpoint i) := by
    have he := s.nonempty.subset_singleton_iff.mp hs.1
    exact ⟨he ▸ fun _ hmem => hmem, Finset.empty_subset _⟩
  exact hnt _ (seesTip _ ht) (hpy _ (seesTip _ hy))

theorem branchingGrz_mem_L (p q : Formula) : branchingGrz p q ∈ L := by
  intro V z _
  by_contra hn
  obtain ⟨i, _, _, hsplit⟩ := grz_detect hn
  apply hsplit
  exact ⟨fun _ hc => (active_single_color V i true p hc).elim,
    fun _ hc => (active_single_color V i false p hc).elim⟩

/-- The two-cell cycle detector, with the branching condition guarding both cells. -/
def branchingCycle (p q : Formula) : Formula :=
  let C := twoEndpointColors p
  let yes := conj C q
  let no := conj C q.neg
  conj C (conj (imp yes no.dia).box (imp no yes.dia).box)

/-- A guarded cycle supplies a counterexample to the guarded Grzegorczyk instance
somewhere in its cone. This verifies the separating formula in cycle form too. -/
theorem branchingCycle_neg_mem_L (p q : Formula) : (branchingCycle p q).neg ∈ L := by
  intro V z hz hcycle
  let C := twoEndpointColors p
  let yes := conj C q
  let no := conj C q.neg
  let B := imp C q
  obtain ⟨hC, h⟩ := (sat_conj ..).mp hcycle
  obtain ⟨down, up⟩ := (sat_conj ..).mp h
  have step {x : Point} (hx : Sees z x) (hyes : Sat V x yes) :
      ∃ y, Sees x y ∧ Sat V y no := (sat_dia ..).mp (down x hx hyes)
  have getNo : ∃ y, Sees z y ∧ Sat V y no := by
    by_cases hq : Sat V z q
    · exact step (Sees.refl _) ((sat_conj ..).mpr ⟨hC, hq⟩)
    · exact ⟨z, Sees.refl _, (sat_conj ..).mpr ⟨hC, hq⟩⟩
  obtain ⟨y, hzy, hn⟩ := getNo
  obtain ⟨hCy, hny⟩ := (sat_conj ..).mp hn
  have hg : Sat V y B.grz := branchingGrz_mem_L p q V y (hz.mono hzy)
  exact hny (hg (by
    intro x hyx hbox hCx
    by_contra hnx
    have hzx := hzy.trans hyx
    obtain ⟨t, hxt, ht⟩ := (sat_dia ..).mp (up x hzx ((sat_conj ..).mpr ⟨hCx, hnx⟩))
    obtain ⟨u, htu, hu⟩ := step (hzx.trans hxt) ht
    obtain ⟨hCu, hnu⟩ := (sat_conj ..).mp hu
    exact hnu (hbox t hxt (fun _ => ((sat_conj ..).mp ht).2) u htu hCu)) hCy)

namespace SplitFork

/-- (true, b) is one of the two roots, (false, b) one of the two tips. -/
private abbrev World := Bool × Bool
private instance : LE World := ⟨fun w t => w.1 = true ∨ w = t⟩
private instance (w t : World) : Decidable (w ≤ t) :=
  inferInstanceAs (Decidable (w.1 = true ∨ w = t))

private def tips (w : World) : Finset Bool :=
  if w.1 then Finset.univ else {w.2}

private theorem fork_refl : ∀ w : World, w ≤ w := by decide
private theorem fork_trans : ∀ w t u : World, w ≤ t → t ≤ u → w ≤ u := by decide
private theorem tip_only : ∀ (b : Bool) (w : World), (false, b) ≤ w → w = (false, b) := by decide
private theorem sees_tip : ∀ (w : World) (b : Bool), w ≤ (false, b) ↔ b ∈ tips w := by decide
private theorem tips_nonempty : ∀ w : World, (tips w).Nonempty := by decide
private theorem tips_forth : ∀ w t : World, w ≤ t → tips t ⊆ tips w := by decide
private theorem tips_back : ∀ (w : World) (K : Finset Bool), K.Nonempty → K ⊆ tips w →
    ∃ t, w ≤ t ∧ tips t = K := by decide

private abbrev Holds := @orderSat World _
private def valid : Logic := {B | ∀ V w, Holds V w B}

private theorem fork_subst (V : ℕ → World → Prop) (s : ℕ → Formula) (w : World)
    (B : Formula) : Holds V w (B.subst s) ↔ Holds (fun i t => Holds V t (s i)) w B := by
  induction B generalizing w with
  | atom | bot => rfl
  | imp B C hb hc => simp only [subst, Holds, orderSat, hb, hc]
  | box B hb => simp only [subst, Holds, orderSat, hb]

private theorem fork_dia (V : ℕ → World → Prop) (w : World) (B : Formula) :
    Holds V w B.dia ↔ ∃ t, w ≤ t ∧ Holds V t B := by
  classical
  change (¬∀ t, w ≤ t → ¬Holds V t B) ↔ _
  simp only [not_forall, not_not, exists_prop]

private theorem tip_row (V : ℕ → World → Prop) (b : Bool) (B : Formula) :
    Holds V (false, b) B ↔ row (fun p => V p (false, b)) B := by
  induction B with
  | atom | bot => rfl
  | imp B C hb hc => simp only [Holds, orderSat, row, hb, hc]
  | box B hb =>
    exact ⟨fun h => hb.mp (h _ (fork_refl _)), fun h t ht => tip_only _ _ ht ▸ hb.mpr h⟩

private theorem fork_subset {X : Finset ℕ} {A : ℕ → Formula} (hP : RowPartition X A) :
    subsetPrinciple X A ∈ valid := by
  classical
  intro V w
  let S : SubsetSemantics World :=
    ⟨Holds V, fun _ => ⟨id, fun _ _ => Iff.rfl⟩, (· ≤ ·), fun _ _ => Iff.rfl⟩
  let c (b : Bool) := (hP (fun p => V p (false, b))).exists.choose
  have hc (b : Bool) : c b ∈ X ∧ row (fun p => V p (false, b)) (A (c b)) :=
    (hP _).exists.choose_spec
  have hcell (b : Bool) (i : ℕ) (hi : i ∈ X) :
      Holds V (false, b) (A i) ↔ c b = i := by
    rw [tip_row]
    exact ⟨fun h => (hP _).unique (hc b) ⟨hi, h⟩, fun h => h ▸ (hc b).2⟩
  apply S.subset_principle (fun t => (tips t).image c) (fun t => (tips_nonempty t).image c)
  · intro t i hi
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hi
    exact (hc b).1
  · intro t i hi
    change Holds _ _ _ ↔ _
    rw [fork_dia]
    constructor
    · rintro ⟨y, hty, hy⟩
      obtain ⟨b, hb⟩ := tips_nonempty y
      exact Finset.mem_image.mpr ⟨b, tips_forth _ _ hty hb,
        (hcell _ _ hi).mp (hy _ ((sees_tip _ _).mpr hb))⟩
    · intro h
      obtain ⟨b, hb, he⟩ := Finset.mem_image.mp h
      exact ⟨(false, b), (sees_tip _ _).mpr hb, fun y hy => tip_only _ _ hy ▸ (hcell _ _ hi).mpr he⟩
  · exact fun t y ht => Finset.image_subset_image (tips_forth _ _ ht)
  · intro t Z hn hz
    let K := (tips t).filter (fun b => c b ∈ Z)
    have him : K.image c = Z := by
      ext i
      constructor
      · intro hi
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hi
        exact (Finset.mem_filter.mp hb).2
      · intro hi
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (hz hi)
        exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hi⟩, rfl⟩
    obtain ⟨i, hi⟩ := hn
    obtain ⟨b, hb, _⟩ := Finset.mem_image.mp (him ▸ hi)
    obtain ⟨y, hty, he⟩ := tips_back t K ⟨b, hb⟩ (Finset.filter_subset _ _)
    exact ⟨y, hty, he ▸ him⟩

private theorem sound : ContainsS4MPlus valid where
  taut h V w := h (Holds V w) ⟨id, fun _ _ => Iff.rfl⟩
  K _ _ _ _ hi ha t ht := hi t ht (ha t ht)
  mp h hi V w := hi V w (h V w)
  nec h V _ t _ := h V t
  sub s h V w := (fork_subst V s w _).mpr (h _ w)
  T _ _ w h := h _ (fork_refl w)
  four _ _ w h t ht u hu := h _ (fork_trans w t u ht hu)
  M B V w h := by
    obtain ⟨b, hb⟩ := tips_nonempty w
    have hw := (sees_tip _ _).mpr hb
    obtain ⟨t, ht, hB⟩ := (fork_dia ..).mp (h _ hw)
    rw [tip_only _ _ ht] at hB
    exact (fork_dia ..).mpr ⟨(false, b), hw, fun y hy => tip_only _ _ hy ▸ hB⟩
  subset _ _ := fork_subset

private def coloring (p : ℕ) (w : World) : Prop :=
  if p = 0 then w = (false, true) else w = (true, true)

private def decideColoring (p : ℕ) (w : World) : Decidable (coloring p w) := by
  unfold coloring
  split <;> infer_instance

private def decideHolds (w : World) (B : Formula) : Decidable (Holds coloring w B) :=
  match B with
  | .atom p => decideColoring p w
  | .bot => inferInstanceAs (Decidable False)
  | .imp B C =>
    letI := decideHolds w B
    letI := decideHolds w C
    inferInstanceAs (Decidable (Holds coloring w B → Holds coloring w C))
  | .box B =>
    letI (t : World) : Decidable (Holds coloring t B) := decideHolds t B
    inferInstanceAs (Decidable (∀ t, w ≤ t → Holds coloring t B))

private theorem counterexample :
    ¬Holds coloring (true, false) (branchingGrz (atom 0) (atom 1)) := by
  let := decideHolds (true, false) (branchingGrz (atom 0) (atom 1))
  decide

theorem branchingGrz_not_mem_S4MPlus : branchingGrz (atom 0) (atom 1) ∉ S4MPlus :=
  fun h => counterexample (h valid sound coloring (true, false))

theorem branchingCycle_neg_not_mem_S4MPlus :
    (branchingCycle (atom 0) (atom 1)).neg ∉ S4MPlus := by
  intro h
  have hc : Holds coloring (true, false) (branchingCycle (atom 0) (atom 1)) := by
    let := decideHolds (true, false) (branchingCycle (atom 0) (atom 1))
    decide
  exact h valid sound coloring (true, false) hc

/-- The paper's exact guarded cycle formula ¬δ₂(C, q) also fails on the split fork. -/
theorem delta2_branching_neg_not_mem_S4MPlus :
    (cycleTest (twoEndpointColors (atom 0)) (atom 1)).neg ∉ S4MPlus := by
  intro h
  have hc : Holds coloring (true, false)
      (cycleTest (twoEndpointColors (atom 0)) (atom 1)) := by
    let := decideHolds (true, false)
      (cycleTest (twoEndpointColors (atom 0)) (atom 1))
    decide
  exact h valid sound coloring (true, false) hc

end SplitFork

/-- The lower bound and the two-copy logic are distinct. -/
theorem S4MPlus_ssubset_L : S4MPlus ⊂ L :=
  Set.ssubset_iff_subset_ne.mpr ⟨S4MPlus_subset_L, fun h =>
    SplitFork.branchingGrz_not_mem_S4MPlus (h ▸ branchingGrz_mem_L (atom 0) (atom 1))⟩

end McKinsey
