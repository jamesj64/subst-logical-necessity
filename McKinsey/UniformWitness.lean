module

public import McKinsey.CycleDetector
public import McKinsey.ClusterSize

/-! One substitution tests the necessity of the Grzegorczyk axiom in every
McKinsey valuation over a prescribed assignment. -/
@[expose] public section

namespace McKinsey
open Formula

namespace UniformWitness

/-- Truth on an arbitrary relational frame, including infinite preorders. -/
def holds {W : Type*} (R : W → W → Prop) (V : ℕ → W → Prop) (x : W) : Formula → Prop
  | .atom p => V p x
  | .bot => False
  | .imp A B => holds R V x A → holds R V x B
  | .box A => ∀ y, R x y → holds R V y A

/-- The antecedent of G(H) is true throughout every reflexive transitive frame. -/
theorem theta_separator {W : Type*} {R : W → W → Prop}
    (refl : ∀ x, R x x) (trans : ∀ {x y z}, R x y → R y z → R x z)
    (V : ℕ → W → Prop) (r : Formula) (x : W) : holds R V x (separator r).theta := by
  classical
  intro hbox
  change (¬ holds R V x r.grz.box) → holds R V x r
  intro hno
  change ¬ ∀ y, R x y → holds R V y r.grz at hno
  push Not at hno
  obtain ⟨y, hxy, hgy⟩ := hno
  change ¬ (holds R V y r.theta.box → holds R V y r) at hgy
  obtain ⟨hθ, hnr⟩ := not_imp.mp hgy
  have hbad : ¬ ∀ z, R y z → holds R V z r → ∀ t, R z t → holds R V t r :=
    fun h => hnr (hθ y (refl y) h)
  push Not at hbad
  obtain ⟨z, hyz, hrz, t, hzt, hnrt⟩ := hbad
  have hHz : holds R V z (separator r) := fun _ => hrz
  have hθt : holds R V t r.theta.box :=
    fun u htu => hθ u (trans hyz (trans hzt htu))
  have hHt := hbox z (trans hxy hyz) hHz t hzt
  exact False.elim (hnrt (hHt (fun hg => hnrt (hg t (refl t) hθt))))

/-- One substitution extends another by a further simultaneous substitution. -/
private def extendsSubst (s t : ℕ → Formula) : Prop :=
  ∃ u : ℕ → Formula, t = fun p => (s p).subst u

private theorem extends_refl (s : ℕ → Formula) : extendsSubst s s :=
  ⟨atom, by simp⟩

private theorem extends_trans {s t u : ℕ → Formula} (hst : extendsSubst s t)
    (htu : extendsSubst t u) : extendsSubst s u := by
  obtain ⟨a, rfl⟩ := hst
  obtain ⟨b, rfl⟩ := htu
  exact ⟨_, funext (fun p => subst_comp a b (s p))⟩

private theorem subst_truth {v : Formula → Prop} (hc : IsClassical v) (hm : IsMcKinsey v)
    (A : Formula) (s : ℕ → Formula) :
    holds extendsSubst (fun p t => v (t p)) s A ↔ v (A.subst s) := by
  induction A generalizing s with
  | atom => rfl
  | bot => exact (iff_false_intro hc.1).symm
  | imp A B ha hb => exact (imp_congr (ha s) (hb s)).trans (hc.2 ..).symm
  | box A ih =>
    change (∀ t, extendsSubst s t → _) ↔ v (box (A.subst s))
    rw [hm]
    constructor
    · intro h u
      rw [subst_comp]
      exact (ih _).mp (h _ ⟨u, rfl⟩)
    · rintro h t ⟨u, rfl⟩
      exact (ih _).mpr (by simpa only [subst_comp] using h u)

theorem grz_separator_iff {v : Formula → Prop} (hc : IsClassical v) (hm : IsMcKinsey v)
    (r : Formula) : v (separator r).grz ↔ v (separator r) := by
  have hbox : v (separator r).theta.box := (hm _).mpr fun s =>
    (subst_truth hc hm _ s).mp (theta_separator extends_refl extends_trans _ r s)
  exact (hc.2 ..).trans (imp_iff_right hbox)

private theorem grz_double_neg {v : Formula → Prop} (hc : IsClassical v) (hm : IsMcKinsey v)
    (r : Formula) : v r.neg.neg.grz ↔ v r.grz := by
  classical
  have truth (A : Formula) :
      holds extendsSubst (fun p t => v (t p)) atom A ↔ v A := by
    simpa only [subst_id] using subst_truth hc hm A atom
  rw [← truth _, ← truth r.grz]
  simp [grz, theta, neg, holds]

/-- Taking the negation of the schematic letter preserves necessity of G. -/
private theorem box_grz_neg {v : Formula → Prop} (hc : IsClassical v) (hm : IsMcKinsey v)
    (p : ℕ) : v (atom p).neg.grz.box ↔ v (atom p).grz.box := by
  constructor
  · intro h
    apply (hm _).mpr
    intro s
    exact (grz_double_neg hc hm (s p)).mp ((hm _).mp h (fun q => (s q).neg))
  · intro h
    exact (hm _).mpr fun s => (hm _).mp h (fun q => (s q).neg)

/-- For each assignment, either p or its negation supplies a literal for which
G(H) and the necessity of the whole Grzegorczyk scheme agree in every extension. -/
theorem single_instance (a : Assignment) (p : ℕ) :
    ∃ r, (r = atom p ∨ r = (atom p).neg) ∧
      ∀ v, IsClassical v → IsMcKinsey v → atoms v = a →
        ¬v r ∧ (v (separator r).grz ↔ v (atom p).grz.box) := by
  classical
  have test (r : Formula) (v : Formula → Prop) (hc : IsClassical v) (hm : IsMcKinsey v)
      (hr : ¬v r) : v (separator r).grz ↔ v r.grz.box := by
    rw [grz_separator_iff hc hm, separator, disj, neg, hc.2, hc.2]
    simp [hc.1, hr]
  by_cases hap : a p
  · refine ⟨(atom p).neg, Or.inr rfl, ?_⟩
    intro v hc hm ha
    have hp : v (atom p) := show atoms v p from ha ▸ hap
    have hr : ¬v (atom p).neg := fun h => hc.1 ((hc.2 ..).mp h hp)
    exact ⟨hr, (test _ _ hc hm hr).trans (box_grz_neg hc hm p)⟩
  · refine ⟨atom p, Or.inl rfl, ?_⟩
    intro v hc hm ha
    have hr : ¬v (atom p) := show ¬atoms v p from ha ▸ hap
    exact ⟨hr, test _ _ hc hm hr⟩

/-- A depth-three replacement built from the depth-two guarded cycle test. -/
def cycleSeparator (s r : Formula) : Formula := disj (cycleTest s r).neg.box r

private theorem cycle_iff {W : Type*} (R : W → W → Prop) (V : ℕ → W → Prop)
    (s r : Formula) (x : W) : holds R V x (cycleTest s r) ↔ holds R V x s ∧
      ∀ y, R x y → holds R V y s →
        (∃ z, R y z ∧ holds R V z s ∧ holds R V z r) ∧
        (∃ z, R y z ∧ holds R V z s ∧ ¬holds R V z r) := by
  classical
  simp [cycleTest, conj, dia, neg, holds]
  intro _
  constructor
  · intro h y hxy hs
    obtain ⟨z, hyz, hsz, hrz, hneg⟩ := h y hxy hs
    exact ⟨⟨z, hyz, hsz, hrz⟩, hneg⟩
  · intro h y hxy hs
    obtain ⟨⟨z, hyz, hsz, hrz⟩, hneg⟩ := h y hxy hs
    exact ⟨z, hyz, hsz, hrz, hneg⟩

/-- The depth-three witness also has its Grzegorczyk antecedent secured in S4. -/
theorem theta_cycleSeparator {W : Type*} {R : W → W → Prop}
    (refl : ∀ x, R x x) (trans : ∀ {x y z}, R x y → R y z → R x z)
    (V : ℕ → W → Prop) (s r : Formula) (x : W) : holds R V x (cycleSeparator s r).theta := by
  classical
  intro hbox hpossible
  change ¬ ∀ y, R x y → ¬holds R V y (cycleTest s r) at hpossible
  push Not at hpossible
  obtain ⟨y, hxy, htest⟩ := hpossible
  obtain ⟨hsy, closed⟩ := (cycle_iff ..).mp htest
  obtain ⟨z, hyz, hsz, hrz⟩ := (closed y (refl y) hsy).1
  obtain ⟨t, hzt, hst, hnrt⟩ := (closed z hyz hsz).2
  have htest_t : holds R V t (cycleTest s r) :=
    (cycle_iff ..).mpr ⟨hst, fun u htu => closed u (trans hyz (trans hzt htu))⟩
  have hHz : holds R V z (cycleSeparator s r) := fun _ => hrz
  have hHt := hbox z (trans hxy hyz) hHz t hzt
  exact False.elim (hnrt (hHt (fun hn => hn t (refl t) htest_t)))

private theorem holds_point (V : Model) (x : Point) (A : Formula) :
    holds Sees V x A ↔ Sat V x A := by
  induction A generalizing x with
  | atom | bot => rfl
  | imp A B ha hb => exact imp_congr (ha x) (hb x)
  | box A ih => exact forall_congr' fun y => imp_congr_right fun _ => ih y

/-- The concrete replacement has exactly depth three, at every assignment
including the two constant assignments. Its G-instance is false for L and true for Med. -/
theorem explicit_depth_three_instance (a : Assignment) :
    ∃ r, (r = atom 0 ∨ r = (atom 0).neg) ∧
      (cycleSeparator (atom 1) r).depth = 3 ∧
      ¬eval L a (cycleSeparator (atom 1) r).grz ∧ eval Med a (cycleSeparator (atom 1) r).grz := by
  classical
  let r : Formula := if a 0 then (atom 0).neg else atom 0
  let V : Model := fun p z =>
    (p = 1 ∧ z.H.Nonempty) ∨ (p = 0 ∧ (z.bit = true ↔ ¬a 0))
  have literal : r = atom 0 ∨ r = (atom 0).neg := by by_cases ha : a 0 <;> simp [r, ha]
  have depth_r : r.depth = 0 := by rcases literal with h | h <;> simp [h, depth]
  have hr : ¬eval L a r := by by_cases ha : a 0 <;> simp [r, ha]
  have hguard (b : Bool) : Sat V (active 0 b) (atom 1) := by simp [V, active]
  have mark : CycleMarked V (atom 1) r 0 := by
    refine ⟨by simp [V, endpoint], fun b => ⟨b, hguard b, ?_⟩⟩
    by_cases ha : a 0 <;> simp [r, V, active, ha]
  have hθ : (cycleSeparator (atom 1) r).theta ∈ L := by
    intro M x _
    exact (holds_point ..).mp
      (theta_cycleSeparator Sees.refl (fun h k => h.trans k) M (atom 1) r x)
  refine ⟨r, literal, by simp [cycleSeparator, depth, depth_cycleTest, depth_r], ?_, ?_⟩
  · intro h
    obtain hH | hH := (eval_disj ..).mp (h hθ)
    · exact hH V (active 0 true) (Or.inl rfl) (marked_cycle mark (hguard true))
    · exact hr hH
  · intro _
    apply (eval_disj ..).mpr
    left
    intro M z hz htest
    obtain ⟨i, hi, _⟩ := cycle_detect htest
    rcases hz with he | he
    · cases he
    · simp [he] at hi

private theorem holds_order {W : Type*} [LE W] (V : ℕ → W → Prop) (x : W) (A : Formula) :
    holds (· ≤ ·) V x A ↔ orderSat V x A := by
  induction A generalizing x with
  | atom | bot => rfl
  | imp A B ha hb => exact imp_congr (ha x) (hb x)
  | box A ih => exact forall_congr' fun y => imp_congr_right fun _ => ih y

/-- The same depth-three replacement works simultaneously at every non-Medvedev
stage of the hierarchy, including the unbounded finite-cluster limit. -/
theorem explicit_depth_three_all_stages (a : Assignment) :
    ∃ r, (r = atom 0 ∨ r = (atom 0).neg) ∧
      (cycleSeparator (atom 1) r).depth = 3 ∧
      (∀ k, 2 ≤ k → ¬eval (ClusterSize.stage k) a (cycleSeparator (atom 1) r).grz) ∧
      ¬eval ClusterSize.omegaStage a (cycleSeparator (atom 1) r).grz ∧
      eval Med a (cycleSeparator (atom 1) r).grz := by
  obtain ⟨r, hlit, hd, hL, hMed⟩ := explicit_depth_three_instance a
  have hθ : (cycleSeparator (atom 1) r).theta ∈ ClusterSize.omegaStage := by
    intro n q T e V z
    exact (holds_order V z _).mp
      (theta_cycleSeparator (fun _ => le_rfl) (fun h k => le_trans h k) V (atom 1) r z)
  have transfer (Γ : Logic) (hΓ : Γ ⊆ L) (hθΓ : (cycleSeparator (atom 1) r).theta ∈ Γ) :
      ¬eval Γ a (cycleSeparator (atom 1) r).grz := by
    intro h
    apply hL
    intro _
    apply (eval_disj ..).mpr
    obtain hb | hr := (eval_disj ..).mp (h hθΓ)
    · exact Or.inl (hΓ hb)
    · right
      rcases hlit with he | he <;> simpa only [he, eval_atom, eval_neg] using hr
  have stage_le_L (k : ℕ) (hk : 2 ≤ k) : ClusterSize.stage k ⊆ L := by
    rw [← ClusterSize.stage_two_eq_L]
    exact fun A h n q T e hb => h n q T e fun i hi => lt_of_lt_of_le (hb i hi) hk
  refine ⟨r, hlit, hd, fun k hk => transfer _ (stage_le_L k hk)
    ((ClusterSize.omega_strict_stage k (by omega)).1 hθ), ?_, hMed⟩
  apply transfer _ _ hθ
  exact Set.Subset.trans (ClusterSize.omega_strict_stage 2 (by decide)).1 (stage_le_L 2 le_rfl)

/-- Failure of Grzegorczyk itself marks a guarded cycle: use the points
that still see a counterexample to the letter as the guard. -/
theorem guarded_cycle_of_grz_failure {W : Type*} {R : W → W → Prop}
    (refl : ∀ x, R x x) (trans : ∀ {x y z}, R x y → R y z → R x z)
    (V : ℕ → W → Prop) (B : Formula) (y : W) (h : ¬holds R V y B.grz) :
    holds R V y (cycleTest B.box.neg B) := by
  classical
  obtain ⟨hb, hf⟩ := not_imp.mp h
  apply (cycle_iff ..).mpr
  refine ⟨fun hall => hf (hall y (refl y)), fun t hyt ht => ?_⟩
  change ¬ ∀ w, R t w → holds R V w B at ht
  push Not at ht
  obtain ⟨w, htw, hfw⟩ := ht
  have hbad : ¬∀ z, R w z → holds R V z B → ∀ u, R z u → holds R V u B :=
    fun hall => hfw (hb w (trans hyt htw) hall)
  push Not at hbad
  obtain ⟨z, hwz, hpz, u, hzu, hfu⟩ := hbad
  exact ⟨⟨z, trans htw hwz, fun hall => hfu (hall u hzu), hpz⟩,
    ⟨w, htw, fun hall => hfw (hall w (refl w)), hfw⟩⟩

/-- With any distinct letters `p,s`, choose the literal in `p` false at the
prescribed assignment. The same depth-three replacement tests Grzegorczyk
in every McKinsey extension, even outside the constructed hierarchy. -/
theorem universal_depth_three_instance_of_ne (a : Assignment) (p s : ℕ) (hps : p ≠ s) :
    ∃ r, (r = atom p ∨ r = (atom p).neg) ∧
      (cycleSeparator (atom s) r).depth = 3 ∧
      ∀ v, IsClassical v → IsMcKinsey v → atoms v = a →
        ¬v r ∧ (v (cycleSeparator (atom s) r).grz ↔ v (atom p).grz.box) := by
  classical
  obtain ⟨r, hlit, old⟩ := single_instance a p
  have hd : r.depth = 0 := by rcases hlit with he | he <;> simp [he, depth]
  refine ⟨r, hlit, by simp [cycleSeparator, depth, hd, depth_cycleTest], ?_⟩
  intro v hc hm ha
  have hr := (old v hc hm ha).1
  refine ⟨hr, ?_⟩
  let H := cycleSeparator (atom s) r
  have truth (A : Formula) : holds extendsSubst (fun p t => v (t p)) atom A ↔ v A := by
    simpa only [subst_id] using subst_truth hc hm A atom
  constructor
  · intro h
    have hθ : v H.theta.box := (hm _).mpr fun t =>
      (subst_truth hc hm _ t).mp (theta_cycleSeparator extends_refl extends_trans _ _ _ t)
    have hH : v H := (hc.2 ..).mp h hθ
    have hdNeg : v (cycleTest (atom s) r).neg.box := by
      by_contra hn
      apply hr
      exact (hc.2 ..).mp hH ((hc.2 ..).mpr fun h => (hn h).elim)
    have hGr : v r.grz.box := by
      apply (hm _).mpr
      intro t
      let B := r.subst t
      let u : ℕ → Formula := fun j => if j = s then B.box.neg else t j
      have hr' : r.subst u = B := by
        change r.subst u = r.subst t
        rcases hlit with he | he <;> simp [he, u, subst, neg, hps]
      have hu : ((cycleTest (atom s) r).neg).subst u = (cycleTest B.box.neg B).neg := by
        change (cycleTest (u s) (r.subst u)).neg = _
        simp [hr', u]
      have hNo : ¬v (cycleTest B.box.neg B) := by
        have hinst := (hm _).mp hdNeg u
        rw [hu] at hinst
        exact fun hye => hc.1 ((hc.2 ..).mp hinst hye)
      change v B.grz
      apply (truth _).mp
      by_contra hfail
      exact hNo ((truth _).mp (guarded_cycle_of_grz_failure extends_refl extends_trans _ _ _ hfail))
    rcases hlit with he | he
    · simpa only [he] using hGr
    · exact (box_grz_neg hc hm p).mp (he ▸ hGr)
  · intro hg
    exact (hm _).mp hg (fun _ => H)

/-- The concrete test on letters zero and one. -/
theorem universal_depth_three_instance (a : Assignment) :
    ∃ r, (r = atom 0 ∨ r = (atom 0).neg) ∧
      (cycleSeparator (atom 1) r).depth = 3 ∧
      ∀ v, IsClassical v → IsMcKinsey v → atoms v = a →
        (v (cycleSeparator (atom 1) r).grz ↔ v (atom 0).grz.box) := by
  obtain ⟨r, hr, hd, test⟩ := universal_depth_three_instance_of_ne a 0 1 (by decide)
  exact ⟨r, hr, hd, fun v hc hm ha => (test v hc hm ha).2⟩

end UniformWitness
end McKinsey
