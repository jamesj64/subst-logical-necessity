module

public import McKinsey.StrictLower
public import McKinsey.Upper

/-! The branching-cycle separator belongs to external validity. The two
necessary transition implications would have to hold on a passive fork whose
terminal valuations are the two Boolean rows supplied by the branching guard. -/

@[expose] public section

namespace McKinsey
open Formula

private theorem truth_at_endpoint (V : Model) (i : ℕ) (B : Formula) :
    Sat V (endpoint i) B ↔ row (fun p => V p (endpoint i)) B := by
  induction B with
  | atom | bot => rfl
  | imp A B ihA ihB => exact imp_congr ihA ihB
  | box A ih =>
    exact ⟨fun h => ih.mp (h _ (Sees.refl _)), fun h t ht => endpoint_only ht ▸ ih.mpr h⟩

private theorem mckinsey_no_branching_cycle {v : Formula → Prop} (hc : IsClassical v)
    (hm : IsMcKinsey v) (p q : Formula) : ¬ v (branchingCycle p q) := by
  classical
  intro h
  let C := twoEndpointColors p
  let yes := conj C q
  let no := conj C q.neg
  have split (A B : Formula) : v (conj A B) ↔ v A ∧ v B := by
    simp [conj, neg, hc.2, hc.1]
  obtain ⟨hC, hbox⟩ := (split ..).mp h
  obtain ⟨hp, hnp⟩ := (split ..).mp hC
  obtain ⟨a, ha⟩ := (diaBox_iff_row hc hm p).mp hp
  obtain ⟨b, hb⟩ := (diaBox_iff_row hc hm p.neg).mp hnp
  obtain ⟨hdown, hup⟩ := (split ..).mp hbox
  let root : Point := ⟨{0, 1}, ∅, by simp, by simp, false, by simp⟩
  let V : Model := fun j t => if t.Y = {0} then a j else b j
  have row0 : (fun j => V j (endpoint 0)) = a := by simp [V, endpoint]
  have row1 : (fun j => V j (endpoint 1)) = b := by simp [V, endpoint]
  have sees0 : Sees root (endpoint 0) := ⟨by simp [root, endpoint], by simp [endpoint]⟩
  have sees1 : Sees root (endpoint 1) := ⟨by simp [root, endpoint], by simp [endpoint]⟩
  have stable (B : Formula) (i : ℕ) (hi : Sees root (endpoint i))
      (hr : row (fun j => V j (endpoint i)) B) : Sat V root B.box.dia :=
    (sat_dia ..).mpr ⟨_, hi, fun t ht => endpoint_only ht ▸ (truth_at_endpoint V i B).mpr hr⟩
  have atRoot : Sat V root C := (sat_conj ..).mpr
    ⟨stable p 0 sees0 (row0 ▸ ha), stable p.neg 1 sees1 (row1 ▸ hb)⟩
  have down : imp yes no.dia ∈ Med := boxed_subset_med hc hm hdown
  have up : imp no yes.dia ∈ Med := boxed_subset_med hc hm hup
  have liftBox {B : Formula} (hB : B ∈ Med) : Sat V root B.box :=
    fun t ht => hB V t ((show Allowed false root from Or.inr rfl).mono ht)
  exact branchingCycle_neg_mem_L p q V root (Or.inl rfl)
    ((sat_conj ..).mpr ⟨atRoot, (sat_conj ..).mpr ⟨liftBox down, liftBox up⟩⟩)

/-- The negated guarded cycle passes every full substitutional valuation. -/
theorem branchingCycle_neg_mem_ValM (p q : Formula) : (branchingCycle p q).neg ∈ ValM := by
  intro v hc hm s
  apply (hc.2 ..).mpr
  exact fun h => (mckinsey_no_branching_cycle hc hm (p.subst s) (q.subst s) h).elim

/-- Bacon and Fine's axiom scheme is strictly weaker than external validity. -/
theorem S4MPlus_ssubset_ValM : S4MPlus ⊂ ValM :=
  Set.ssubset_iff_subset_ne.mpr ⟨S4MPlus_subset_ValM, fun he =>
    SplitFork.branchingCycle_neg_not_mem_S4MPlus (he ▸ branchingCycle_neg_mem_ValM (atom 0) (atom 1))⟩

private theorem mckinsey_no_delta2_branching {v : Formula → Prop} (hc : IsClassical v)
    (hm : IsMcKinsey v) (p q : Formula) : ¬ v (cycleTest (twoEndpointColors p) q) := by
  intro h
  let C := twoEndpointColors p
  have split (A B : Formula) : v (conj A B) ↔ v A ∧ v B := by
    simp [conj, neg, hc.2, hc.1]
  obtain ⟨hC, hbox⟩ := (split ..).mp h
  apply mckinsey_no_branching_cycle hc hm p q
  refine (split ..).mpr ⟨hC, (split ..).mpr ⟨(hm _).mpr fun s => ?_, (hm _).mpr fun s => ?_⟩⟩
  · apply (hc.2 ..).mpr
    intro hcq
    have hCs : v (C.subst s) := ((split ..).mp hcq).1
    exact ((split ..).mp ((hc.2 ..).mp ((hm _).mp hbox s) hCs)).2
  · apply (hc.2 ..).mpr
    intro hcnq
    have hCs : v (C.subst s) := ((split ..).mp hcnq).1
    exact ((split ..).mp ((hc.2 ..).mp ((hm _).mp hbox s) hCs)).1

/-- The paper's exact formula ¬δ₂(C, q) belongs to external validity. -/
theorem delta2_branching_neg_mem_ValM (p q : Formula) :
    (cycleTest (twoEndpointColors p) q).neg ∈ ValM := by
  intro v hc hm s
  apply (hc.2 ..).mpr
  exact fun h => (mckinsey_no_delta2_branching hc hm (p.subst s) (q.subst s) h).elim

/-- Explicit separation of S4M+ and ValM witnessed by ¬δ₂(C, q). -/
theorem delta2_branching_separates :
    (cycleTest (twoEndpointColors (atom 0)) (atom 1)).neg ∈ ValM \ S4MPlus :=
  ⟨delta2_branching_neg_mem_ValM (atom 0) (atom 1),
    SplitFork.delta2_branching_neg_not_mem_S4MPlus⟩

end McKinsey
