import McKinsey.FiniteIntersections
import McKinsey.EdgeClusterDetector

/-! Tests for the actual fixed-point question, independent of our frame bounds. -/
namespace McKinsey.ExternalDecision
open Formula
open ClusterSize (ord_conj)

/-- A binary pair suffices: a previously omitted finite panel is packaged
as one disjunction of boxes before adjoining the next omitted formula. -/
theorem forward_iff_binary :
    ValM ⊆ metaLogic ValM ↔
      ∀ A B : Formula, A ∉ ValM → B ∉ ValM →
        ∃ v, IsClassical v ∧ IsMcKinsey v ∧ A ∉ boxedTheory v ∧ B ∉ boxedTheory v := by
  classical
  rw [external_subset_meta_iff_joint_omission]
  constructor
  · intro h A B hA hB
    obtain ⟨v,hc,hm,ho⟩ := h {A,B} (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption)
    exact ⟨v,hc,hm,ho A (by simp),ho B (by simp)⟩
  · intro pairs S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨eval L (fun _ => False), eval_classical .., canonical_mckinsey true _, by simp⟩
    | insert A S _ ih =>
      intro miss
      obtain ⟨w,wc,wm,om⟩ := ih (fun B h => miss B (Finset.mem_insert_of_mem h))
      have hpanel : anyOf S box ∉ ValM := by
        intro yes
        obtain ⟨B,hB,h⟩ := (boxed_disjunction_mem_ValM_iff S).mp yes w wc wm
        exact om B hB h
      obtain ⟨v,hc,hm,hA,hS⟩ := pairs A (anyOf S box) (miss A (Finset.mem_insert_self ..)) hpanel
      have fixed : metaLogic (boxedTheory v) = boxedTheory v :=
        fixed_iff_every_assignment.mpr (assignment_independence hc hm)
      refine ⟨v,hc,hm,fun B hB hb => ?_⟩
      rcases Finset.mem_insert.mp hB with rfl | h
      · exact hA hb
      · exact hS ((FixedIntersection.mem_boxed_panel_iff fixed S).mpr ⟨B,h,hb⟩)

/-- A fixed substitution failure that persists on a finite omission neighborhood
of the proposed intersection. No assumption about bounded modal depth is made. -/
def StableFailure (A : Formula) : Prop :=
  ∃ (a : Assignment) (s : ℕ → Formula) (N : Finset Formula),
    (∀ B ∈ N, B ∉ ValM) ∧
    ∀ v, IsClassical v → IsMcKinsey v →
      (∀ B ∈ N, B ∉ boxedTheory v) → ¬ eval (boxedTheory v) a (A.subst s)

private theorem not_meta_iff (A : Formula) :
    A ∉ metaLogic ValM ↔ ∃ a s, ¬eval ValM a (A.subst s) := by
  classical
  constructor
  · intro h
    by_contra! hn
    apply h
    intro v hc eq s
    have ee : v = eval ValM (atoms v) := (classical_determined hc).trans (by rw [eq])
    exact ee ▸ hn (atoms v) s
  · rintro ⟨a,s,hs⟩ h
    exact hs (h (eval ValM a) (eval_classical ..) rfl s)

private theorem agree_on {v : Formula → Prop} (hc : IsClassical v) (hm : IsMcKinsey v)
    {S : Finset Formula} (omission : ∀ B ∈ S, B ∉ ValM → B ∉ boxedTheory v) :
    ∀ B ∈ S, B ∈ ValM ↔ B ∈ boxedTheory v := by
  intro B h
  refine ⟨fun t => (hm B).mpr (t v hc hm),fun t => ?_⟩
  by_contra n
  exact omission B h n t

theorem stable_iff_not_meta (forward : ValM ⊆ metaLogic ValM) (A : Formula) :
    StableFailure A ↔ A ∉ metaLogic ValM := by
  classical
  constructor
  · rintro ⟨a,s,N,om,fails⟩
    obtain ⟨S,hs⟩ := eval_finite_box_support (A.subst s)
    let M := S.filter (fun B => B ∉ ValM)
    have out : ∀ B ∈ N ∪ M, B ∉ ValM := by
      intro B h; rcases Finset.mem_union.mp h with h | h
      · exact om B h
      · exact (Finset.mem_filter.mp h).2
    obtain ⟨v,hc,hm,hit⟩ := external_subset_meta_iff_joint_omission.mp forward (N∪M) out
    apply (not_meta_iff A).mpr
    refine ⟨a,s,fun h => fails v hc hm (fun B hB => hit B (Finset.mem_union_left _ hB)) ?_⟩
    exact (hs _ _ a (agree_on hc hm fun B hB nB =>
      hit B (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hB,nB⟩)))).mp h
  · intro no
    obtain ⟨a,s,fail⟩ := (not_meta_iff A).mp no
    obtain ⟨S,hs⟩ := eval_finite_box_support (A.subst s)
    refine ⟨a,s,S.filter (fun B => B ∉ ValM),fun _ h => (Finset.mem_filter.mp h).2,?_⟩
    intro v hc hm om h
    apply fail
    exact (hs _ _ a (agree_on hc hm fun B hB nB => om B (Finset.mem_filter.mpr ⟨hB,nB⟩))).mpr h

/-- Exact positive test with no mention of membership in the unknown fixed
theory on the RHS except ordinary membership/nonmembership in external validity. -/
theorem fixed_iff_pair_and_stable :
    metaLogic ValM = ValM ↔
      (∀ A B : Formula, A ∉ ValM → B ∉ ValM →
        ∃ v, IsClassical v ∧ IsMcKinsey v ∧ A ∉ boxedTheory v ∧ B ∉ boxedTheory v) ∧
      ∀ A, A ∉ ValM → StableFailure A := by
  constructor
  · intro eq
    have f : ValM ⊆ metaLogic ValM := by rw [eq]
    exact ⟨forward_iff_binary.mp f,fun A na => (stable_iff_not_meta f A).mpr (by rwa [eq])⟩
  · rintro ⟨pair,stable⟩
    have f := forward_iff_binary.mpr pair
    refine Set.Subset.antisymm (fun A h => ?_) f
    by_contra na
    exact (stable_iff_not_meta f A).mp (stable A na) h

/-- Ground unification of A at some truth-table row is both necessary and
sufficient for a ValM-unifier. All such ground unifiers are uniform across
the entire family of attainable theories. -/
theorem unifiable_iff_row (A : Formula) :
    (∃ s, A.subst s ∈ ValM) ↔ ∃ a, row a A := by
  classical
  constructor
  · rintro ⟨s,hs⟩
    let a : Assignment := fun _ => False
    have hv := hs (eval L a) (eval_classical ..) (canonical_mckinsey true a) (fun p => truthConstant (a p))
    exact ⟨_, (row_subst _ _ _).mp ((grounded_row (eval_classical ..) (canonical_mckinsey true a) a _).mp hv)⟩
  · rintro ⟨a,ha⟩
    refine ⟨fun p => truthConstant (a p),fun v hc hm s => ?_⟩
    rw [subst_comp]
    simpa only [subst_truthConstant] using (grounded_row hc hm a A).mpr ha

/-- In particular a passive rule cannot witness structural incompleteness of ValM. -/
theorem passive_refutation {A : Formula} (no : ¬∃ s, A.subst s ∈ ValM) :
    A.box.neg ∈ ValM := by
  intro v hc hm s
  apply (hc.2 ..).mpr
  intro h
  exfalso
  let a : Assignment := fun _ => False
  have hv := (hm (A.subst s)).mp h (fun p => truthConstant (a p))
  exact no ((unifiable_iff_row A).mpr ⟨_,(row_subst ..).mp ((grounded_row hc hm a _).mp hv)⟩)

structure SubWorld where
  sub : ℕ → Formula

instance : Preorder SubWorld where
  le x y := ∃ s, y.sub = fun p => (x.sub p).subst s
  le_refl x := ⟨Formula.atom,by simp⟩
  le_trans x y z h k := by
    obtain ⟨s,e⟩ := h; obtain ⟨t,f⟩ := k
    exact ⟨fun p => (s p).subst t, by simp only [f,e,subst_comp]⟩

def atAtom (v : Formula → Prop) (p : ℕ) (s : SubWorld) := v (s.sub p)

theorem subst_world_truth {v : Formula → Prop} (hc : IsClassical v) (hm : IsMcKinsey v)
    (A : Formula) (x : SubWorld) : orderSat (atAtom v) x A ↔ v (A.subst x.sub) := by
  induction A generalizing x with
  | atom => rfl
  | bot => exact ⟨False.elim, hc.1⟩
  | imp A B ihA ihB => exact (imp_congr (ihA x) (ihB x)).trans (hc.2 ..).symm
  | box A ih =>
    change (∀ y, x ≤ y → orderSat (atAtom v) y A) ↔ v (A.subst x.sub).box
    rw [hm]
    constructor
    · intro h s
      let y : SubWorld := ⟨fun p => (x.sub p).subst s⟩
      rw [subst_comp]
      exact (ih y).mp (h y ⟨s,rfl⟩)
    · rintro h y ⟨s,e⟩
      apply (ih y).mpr
      simpa only [e,subst_comp] using h s

/-- A local all-false atomic escape guarantees this premise is projective;
boxes inside the premise are not assumed to have any particular truth. -/
def ZeroEscape (A : Formula) : Prop :=
  ∀ (W : Type) (_ : Preorder W) (V : ℕ → W → Prop) (x : W),
    (∀ p, ¬ V p x) → orderSat V x A

def guardSub (A : Formula) (p : ℕ) := conj A.box (atom p)

theorem guard_identity {W : Type} [Preorder W] (V : ℕ → W → Prop) (A B : Formula)
    (x : W) (safe : orderSat V x A.box) :
    orderSat V x (B.subst (guardSub A)) ↔ orderSat V x B := by
  induction B generalizing x with
  | atom p => exact (ord_conj ..).trans ⟨And.right,fun h => ⟨safe,h⟩⟩
  | bot => rfl
  | imp C D ih ih' => exact imp_congr (ih x safe) (ih' x safe)
  | box C ih =>
    have next (y : W) (h : x ≤ y) : orderSat V y A.box := fun t ht => safe t (h.trans ht)
    exact ⟨fun h y hy => (ih y (next y hy)).mp (h y hy),
           fun h y hy => (ih y (next y hy)).mpr (h y hy)⟩

theorem guard_unifier {A : Formula} (esc : ZeroEscape A) : A.subst (guardSub A) ∈ ValM := by
  classical
  intro v hc hm s
  let V := atAtom v
  let x : SubWorld := ⟨s⟩
  apply (subst_world_truth hc hm _ x).mp
  by_cases h : orderSat V x A.box
  · exact (guard_identity V A A x h).mpr (h x le_rfl)
  · let U (p : ℕ) (z : SubWorld) := orderSat V z (guardSub A p)
    have hz := esc SubWorld inferInstance U x (fun p k => h ((ord_conj ..).mp k).1)
    exact (EdgeCluster.map_subst_truth V U id (guardSub A) (fun {_ _} ht=>ht)
      (fun {_ _} ht => ⟨_,ht,rfl⟩) (fun _ _ => Iff.rfl) A x).mpr hz

/-- If the guard substitution unifies A, it transfers any admissibility
instance at ValM into a derivation; A need not have a local escape. -/
theorem guard_rules_derive {A B : Formula} (unifies : A.subst (guardSub A) ∈ ValM)
    (admissible : ∀ s, A.subst s ∈ ValM → B.subst s ∈ ValM) :
    imp A.box B.box ∈ ValM := by
  have hB := valM_normal.nec (admissible _ unifies)
  intro v hc hm s
  apply (hc.2 ..).mpr
  intro hA
  let x : SubWorld := ⟨s⟩
  have safe := (subst_world_truth hc hm A.box x).mpr hA
  apply (subst_world_truth hc hm B.box x).mp
  apply (guard_identity (atAtom v) A B.box x safe).mp
  exact (subst_world_truth hc hm ((B.box).subst (guardSub A)) x).mpr (hB v hc hm s)

theorem escape_rules_derive {A B : Formula} (esc : ZeroEscape A)
    (admissible : ∀ s, A.subst s ∈ ValM → B.subst s ∈ ValM) :
    imp A.box B.box ∈ ValM :=
  guard_rules_derive (guard_unifier esc) admissible

/-- The Grzegorczyk premise itself is also projective. Cut the atom off
outside the safe cone □G(p). Any apparent failure of G of that cut would
immediately produce a further failure *inside* its safe cone. -/
theorem grz_guard_valid {W : Type} [Preorder W] (V : ℕ → W → Prop) (x : W) (p : ℕ) :
    orderSat V x (((atom p).grz).subst (guardSub (atom p).grz)) := by
  classical
  let A := (atom p).grz
  let R := guardSub A p
  change orderSat V x R.grz
  intro hall
  by_contra n
  have ex : ∃ y, x ≤ y ∧ orderSat V y R ∧ ∃ z, y ≤ z ∧ ¬orderSat V z R := by
    by_contra! hn
    exact n ((hall x le_rfl) (fun y hy hR z hz => hn y hy hR z hz))
  obtain ⟨y,hxy,hR,z,hyz,nR⟩ := ex
  have safeY : orderSat V y A.box := ((ord_conj ..).mp hR).1
  have safeZ : orderSat V z A.box := fun t ht => safeY t (hyz.trans ht)
  have g : orderSat V z R.grz := (guard_identity V A A z safeZ).mpr (safeY z hyz)
  exact nR (g (fun t ht => hall t (hxy.trans (hyz.trans ht))))

theorem grz_rules_derive (p : ℕ) {B : Formula}
    (adm : ∀ s, (atom p).grz.subst s ∈ ValM → B.subst s ∈ ValM) :
    imp (atom p).grz.box B.box ∈ ValM := by
  apply guard_rules_derive (A := (atom p).grz) _ adm
  intro v hc hm s
  exact (subst_world_truth hc hm _ ⟨s⟩).mp (grz_guard_valid _ _ p)

/-- Specializes directly to StackResearch.stackSeparator, taking
p = 1, C = ◇(lower cycle) and b = atom 2. -/
theorem guarded_cycle_escape (p : ℕ) (C b : Formula) :
    ZeroEscape (cycleTest (conj (atom p) C) b).neg := by
  intro W _ V x h k
  exact h p ((ord_conj ..).mp ((ord_conj ..).mp k).1).1

end McKinsey.ExternalDecision

#print axioms McKinsey.ExternalDecision.forward_iff_binary
#print axioms McKinsey.ExternalDecision.passive_refutation
#print axioms McKinsey.ExternalDecision.escape_rules_derive

#print axioms McKinsey.ExternalDecision.grz_rules_derive

#print axioms McKinsey.ExternalDecision.fixed_iff_pair_and_stable
