module

public import McKinsey.SyntaxSupport
public import McKinsey.Subset
public import McKinsey.Detector
public import McKinsey.Upper
public import McKinsey.ClusterSize

/-! Bacon and Fine's infinitary rule (R1), §4.2 of *The logic of logical
necessity*. The Grzegorczyk axiom directly witnesses failure of the rule.
This proof does not need the cited characterization of Medvedev's logic. -/

@[expose] public section

namespace McKinsey

open Formula

/-- The consistent complete conjunction assigning exactly the positive set `S`
among the letters `P`. -/
noncomputable def literalDiagram (P S : Finset ℕ) : Formula :=
  allOf P fun p => if p ∈ S then atom p else (atom p).neg

private theorem diagram_agreement {P S : Finset ℕ} {V : Model} {x y : Point}
    (hx : Sat V x (literalDiagram P S)) (hy : Sat V y (literalDiagram P S))
    {p : ℕ} (hp : p ∈ P) : V p x ↔ V p y := by
  have h₁ := (sat_allOf ..).mp hx p hp
  have h₂ := (sat_allOf ..).mp hy p hp
  by_cases hs : p ∈ S <;> simp [hs, Sat, neg] at h₁ h₂ <;> tauto

noncomputable def r1Antecedent (X : Finset ℕ) (A : ℕ → Formula) (C : Formula) : Formula :=
  let P := C.letters ∪ X.biUnion (fun i => (A i).letters)
  conj (subsetD X A X)
    (allOf (X.powerset.filter fun Z => Z.Nonempty) fun Z =>
      anyOf P.powerset fun S => box (imp (subsetD X A Z) (literalDiagram P S)))

/-- With any fixed choice of a propositional partition for each finite
nonempty index set, (R1) infers a conclusion from all of its indexed premises. -/
def R1Closed (Γ : Logic) (cells : (X : Finset ℕ) → X.Nonempty → ℕ → Formula) : Prop :=
  ∀ C, (∀ (X : Finset ℕ) (hX : X.Nonempty), imp (r1Antecedent X (cells X hX) C) C ∈ Γ) → C ∈ Γ

/-- Every (R1) premise for `G(p)` is valid on every clustered frame. The
two copies required by a counterexample share one subset descriptor, and the
premise assigns that whole descriptor one value of `p`. -/
theorem r1_grz_premise (p : ℕ) {X : Finset ℕ} {A : ℕ → Formula}
    (hP : RowPartition X A) :
    imp (r1Antecedent X A (atom p).grz) (atom p).grz ∈ L := by
  classical
  intro V z _ h
  by_contra hg
  obtain ⟨i, hi, hm⟩ := grz_detect hg
  have hs := subsetPrinciple_mem_L hP V (active i false) (Or.inl rfl)
  obtain ⟨Z, hZ, h₀⟩ := (sat_anyOf ..).mp hs
  have h₁ := (subsetD_cluster (active_sees_active i false true)
    (active_sees_active i true false)).mp h₀
  have hall := (sat_conj ..).mp h |>.2
  have hsome := (sat_allOf ..).mp hall Z hZ
  obtain ⟨S, _, hbox⟩ := (sat_anyOf ..).mp hsome
  have hd₀ := hbox (active i false) (sees_active_of_mem hi false) h₀
  have hd₁ := hbox (active i true) (sees_active_of_mem hi true) h₁
  apply hm.2
  apply diagram_agreement hd₀ hd₁
  simp [grz, theta, Formula.letters]

theorem not_R1Closed_of_partition (cells : (X : Finset ℕ) → X.Nonempty → ℕ → Formula)
    (hp : ∀ X hX, RowPartition X (cells X hX)) : ¬ R1Closed L cells := by
  intro h
  exact grz_atom_not_mem_L 0 (h (atom 0).grz fun X hX =>
    r1_grz_premise 0 (hp X hX))

/-- In particular, `L` fails the rule for the explicit first-true-selector
partitions used in the paper's substitution construction. -/
theorem not_R1Closed : ¬ R1Closed L (fun X hX => colorCell X (X.min' hX)) :=
  not_R1Closed_of_partition _ (fun X hX => rowPartition_colorCell (X.min'_mem hX))

section HierarchyR1
open ClusterSize

private theorem ord_diagram_agreement {α : Type*} [LE α] {P S : Finset ℕ} {V : ℕ → α → Prop}
    {x y : α} (hx : orderSat V x (literalDiagram P S)) (hy : orderSat V y (literalDiagram P S))
    {p : ℕ} (hp : p ∈ P) : V p x ↔ V p y := by
  have h₁ := (ord_all V x P _).mp hx p hp
  have h₂ := (ord_all V y P _).mp hy p hp
  by_cases hs : p ∈ S <;> simp [hs, orderSat, neg] at h₁ h₂ <;> tauto

private def tipWorld {n q : ℕ} {T : Finset (Fin n)} {extra : Fin n → Fin (q + 1)}
    (i : Fin n) : World n q T extra :=
  ⟨{i}, ∅, by simp, Finset.empty_subset _, Finset.empty_subset _, 0, by simp⟩

private theorem tip_only {n q : ℕ} {T : Finset (Fin n)} {extra : Fin n → Fin (q + 1)}
    (i : Fin n) (w : World n q T extra) (hw : tipWorld (T := T) (extra := extra) i ≤ w) :
    w = tipWorld i := by
  have hV : w.vertices = {i} := w.nonempty.subset_singleton_iff.mp hw.1
  have hA : w.active = ∅ := Finset.subset_empty.mp hw.2
  have hC : w.copy.val = 0 := by
    by_contra hn
    obtain ⟨j, _, ha, _⟩ := w.copy_ok hn
    simp [hA] at ha
  exact world_ext hV hA (Fin.ext hC)

private theorem ord_tip_row {n q : ℕ} {T : Finset (Fin n)} {extra : Fin n → Fin (q + 1)}
    (V : ℕ → World n q T extra → Prop) (i : Fin n) (B : Formula) :
    orderSat V (tipWorld i) B ↔ row (fun k => V k (tipWorld i)) B := by
  induction B with
  | atom | bot => rfl
  | imp B C hB hC => simp only [orderSat, row, hB, hC]
  | box B hB =>
    exact ⟨fun h => hB.mp (h (tipWorld i) le_rfl), fun h w hw => tip_only i w hw ▸ hB.mpr h⟩

/-- Every (R1) premise for `G(p)` is valid across the entire finite-cluster hierarchy,
including the unbounded limit `L_ω`. -/
theorem r1_grz_premise_omega (p : ℕ) {X : Finset ℕ} {A : ℕ → Formula}
    (hP : RowPartition X A) :
    imp (r1Antecedent X A (atom p).grz) (atom p).grz ∈ omegaStage := by
  classical
  intro n q T extra V z h
  by_contra hg
  have hn : ¬ V p z := fun hp => hg (fun _ => hp)
  have hbox : ∀ y, z ≤ y → orderSat V y (atom p).theta := by
    by_contra h'
    exact hg (fun hb => (h' hb).elim)
  let s : Set (World n q T extra) := {y | z ≤ y ∧ ¬ V p y}
  obtain ⟨y, hy⟩ := (Set.toFinite s).exists_maximal (show s.Nonempty from ⟨z, le_rfl, hn⟩)
  obtain ⟨hzy, hny⟩ := hy.1
  have hnbox : ¬ (∀ t, y ≤ t → V p t → ∀ u, t ≤ u → V p u) :=
    fun ht => hny (hbox y hzy ht)
  push Not at hnbox
  obtain ⟨t, hyt, hpt, u, htu, hnu⟩ := hnbox
  have huy : u ≤ y := hy.2 (show u ∈ s from ⟨le_trans (le_trans hzy hyt) htu, hnu⟩)
    (le_trans hyt htu)
  have hty : t ≤ y := le_trans htu huy
  have sameV : t.vertices = y.vertices := Finset.Subset.antisymm hyt.1 hty.1
  have sameA : t.active = y.active := Finset.Subset.antisymm hyt.2 hty.2
  have hne : y ≠ t := fun he => hny (he ▸ hpt)
  have hcopy_ne : y.copy ≠ t.copy := fun hc => hne (world_ext sameV.symm sameA.symm hc)
  have active_sing : ∃ i : Fin n, y.vertices = {i} ∧ y.active = {i} := by
    by_cases hy0 : y.copy.val = 0
    · have ht0 : t.copy.val ≠ 0 := fun ht0 => hcopy_ne (Fin.ext (hy0.trans ht0.symm))
      obtain ⟨i, hv, ha, _⟩ := t.copy_ok ht0
      exact ⟨i, sameV ▸ hv, sameA ▸ ha⟩
    · obtain ⟨i, hv, ha, _⟩ := y.copy_ok hy0
      exact ⟨i, hv, ha⟩
  obtain ⟨i, hyV, _⟩ := active_sing
  have seesTip (w : World n q T extra) (hw : y ≤ w) : w ≤ tipWorld i := by
    have hV : w.vertices = {i} := w.nonempty.subset_singleton_iff.mp (hyV ▸ hw.1)
    exact ⟨by simp [tipWorld, hV], Finset.empty_subset _⟩
  let c := (hP (fun k => V k (tipWorld i))).exists.choose
  have hc : c ∈ X ∧ row (fun k => V k (tipWorld i)) (A c) := (hP _).exists.choose_spec
  have hcell (j : ℕ) (hj : j ∈ X) : orderSat V (tipWorld i) (A j) ↔ j = c := by
    rw [ord_tip_row]
    exact ⟨fun hA => (hP _).unique ⟨hj, hA⟩ hc, fun hEq => hEq ▸ hc.2⟩
  have singleD (w : World n q T extra) (hwy : y ≤ w) :
      orderSat V w (subsetD X A {c}) := by
    rw [subsetD]
    have hcard : ({c} : Finset ℕ).card ≤ 1 := by simp
    simp only [hcard, ↓reduceIte, subsetBase, ord_conj, ord_all]
    constructor
    · intro j hj
      obtain rfl := Finset.mem_singleton.mp hj
      exact (ord_dia ..).mpr ⟨tipWorld i, seesTip w hwy, fun x hx =>
        tip_only i x hx ▸ (hcell c hc.1).mpr rfl⟩
    · intro j hj hdia
      obtain ⟨hjX, hjne⟩ := Finset.mem_sdiff.mp hj
      obtain ⟨x, hwx, hboxA⟩ := (ord_dia ..).mp hdia
      have hxt : x ≤ tipWorld i := seesTip x (le_trans hwy hwx)
      have heq := (hcell j hjX).mp (hboxA (tipWorld i) hxt)
      exact hjne (Finset.mem_singleton.mpr heq)
  have hZ : ({c} : Finset ℕ) ∈ X.powerset.filter (fun Z => Z.Nonempty) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hc.1),
      Finset.singleton_nonempty c⟩
  have hall := ((ord_conj ..).mp h).2
  have hsome := (ord_all ..).mp hall {c} hZ
  obtain ⟨S, _, hSbox⟩ := (ord_any ..).mp hsome
  have hdy := hSbox y hzy (singleD y le_rfl)
  have hdt := hSbox t (le_trans hzy hyt) (singleD t hyt)
  have hmemP : p ∈ (atom p).grz.letters ∪ X.biUnion (fun j => (A j).letters) := by
    simp [grz, theta, Formula.letters]
  exact hny ((ord_diagram_agreement hdy hdt hmemP).mpr hpt)

theorem r1_grz_premise_stage (k : ℕ) (p : ℕ) {X : Finset ℕ} {A : ℕ → Formula}
    (hP : RowPartition X A) :
    imp (r1Antecedent X A (atom p).grz) (atom p).grz ∈ stage k :=
  fun n q T extra _ => r1_grz_premise_omega p hP n q T extra

theorem grz_atom_not_mem_stage (k : ℕ) (hk : 2 ≤ k) (p : ℕ) :
    (atom p).grz ∉ stage k := by
  intro hg
  apply grz_atom_not_mem_L p
  rw [← stage_two_eq_L]
  exact fun n q T extra hb => hg n q T extra fun i hi => lt_of_lt_of_le (hb i hi) hk

theorem grz_atom_not_mem_omegaStage (p : ℕ) : (atom p).grz ∉ omegaStage :=
  fun hg => grz_atom_not_mem_stage 2 le_rfl p (fun n q T extra _ => hg n q T extra)

theorem not_R1Closed_stage (k : ℕ) (hk : 2 ≤ k)
    (cells : (X : Finset ℕ) → X.Nonempty → ℕ → Formula)
    (hp : ∀ X hX, RowPartition X (cells X hX)) : ¬ R1Closed (stage k) cells :=
  fun h => grz_atom_not_mem_stage k hk 0 (h (atom 0).grz fun X hX =>
    r1_grz_premise_stage k 0 (hp X hX))

theorem not_R1Closed_omegaStage
    (cells : (X : Finset ℕ) → X.Nonempty → ℕ → Formula)
    (hp : ∀ X hX, RowPartition X (cells X hX)) : ¬ R1Closed omegaStage cells :=
  fun h => grz_atom_not_mem_omegaStage 0 (h (atom 0).grz fun X hX =>
    r1_grz_premise_omega 0 (hp X hX))

end HierarchyR1

end McKinsey
