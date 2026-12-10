module

public import McKinsey.Core

/-! The Grzegorczyk detector, the separating three-point cone, and the
explicit Grzegorczyk substitution. -/

@[expose] public section

namespace McKinsey

open Formula

/-- The two active copies disagree, and their common endpoint is true. -/
def Marked (Q : Point → Prop) (i : ℕ) : Prop :=
  Q (endpoint i) ∧ ¬ (Q (active i false) ↔ Q (active i true))

theorem marked_surjective {Q : Point → Prop} {i : ℕ} (h : Marked Q i) (b : Bool) :
    ∃ c : Bool, (Q (active i c) ↔ b = true) := by
  classical
  rcases h with ⟨_, h⟩
  by_cases hf : Q (active i false)
  · have ht : ¬ Q (active i true) := fun ht => h ⟨fun _ => ht, fun _ => hf⟩
    cases b
    · exact ⟨true, by simp [ht]⟩
    · exact ⟨false, by simp [hf]⟩
  · have ht : Q (active i true) := by
      by_contra hn
      exact h ⟨fun q => (hf q).elim, fun q => (hn q).elim⟩
    cases b
    · exact ⟨false, by simp [hf]⟩
    · exact ⟨true, by simp [ht]⟩

private theorem bit_false_of_not_dup {z : Point} (hn : ¬ Dup z.Y z.H) :
    z.bit = false :=
  Bool.eq_false_iff.mpr (fun hb => hn (z.bit_ok hb))

theorem endpoint_only {i : ℕ} {z : Point} (hz : Sees (endpoint i) z) :
    z = endpoint i := by
  have hY := z.nonempty.subset_singleton_iff.mp hz.1
  have hH : z.H = ∅ := Finset.subset_empty.mp hz.2
  exact point_ext hY hH (bit_false_of_not_dup (by simp [Dup, hH]))

theorem active_cone {i : ℕ} {b : Bool} {z : Point} (hz : Sees (active i b) z) :
    z = endpoint i ∨ z = active i z.bit := by
  have hY := z.nonempty.subset_singleton_iff.mp hz.1
  rcases Finset.subset_singleton_iff.mp hz.2 with hH | hH
  · exact Or.inl (point_ext hY hH (bit_false_of_not_dup (by simp [Dup, hH])))
  · exact Or.inr (point_ext hY hH rfl)

theorem active_sees_active (i : ℕ) (b c : Bool) : Sees (active i b) (active i c) :=
  ⟨fun _ h => h, fun _ h => h⟩

theorem sees_active_of_mem {z : Point} {i : ℕ} (hi : i ∈ z.H) (b : Bool) :
    Sees z (active i b) :=
  ⟨Finset.singleton_subset_iff.mpr (z.active_le hi), Finset.singleton_subset_iff.mpr hi⟩

/-- Lemma 3, forward direction. Minimize the sum of the two coordinate
cardinalities over false successors. A true successor that returns to a
false point must then have exactly those same coordinates. -/
theorem grz_detect {V : Model} {z : Point} {A : Formula} (h : ¬ Sat V z A.grz) :
    ∃ i ∈ z.H, Marked (fun t => Sat V t A) i := by
  classical
  have hn : ¬ Sat V z A := fun hA => h (fun _ => hA)
  have hbox : ∀ y, Sees z y → Sat V y A.theta := by
    by_contra h'
    exact h (fun hb => (h' hb).elim)
  let rank (y : Point) := y.Y.card + y.H.card
  let P (n : ℕ) := ∃ y, Sees z y ∧ ¬ Sat V y A ∧ rank y = n
  have hex : ∃ n, P n := ⟨rank z, z, Sees.refl z, hn, rfl⟩
  obtain ⟨y, hzy, hny, hmin⟩ := Nat.find_spec hex
  have hnbox : ¬ (∀ t, Sees y t → Sat V t A → ∀ u, Sees t u → Sat V u A) :=
    fun ht => hny (hbox y hzy ht)
  push Not at hnbox
  obtain ⟨t, hyt, ht, u, htu, hnu⟩ := hnbox
  have hle := Nat.find_min' hex (show P (rank u) from
    ⟨u, (hzy.trans hyt).trans htu, hnu, rfl⟩)
  have hsum : y.Y.card + y.H.card ≤ u.Y.card + u.H.card := (le_of_eq hmin).trans hle
  have hy₁ := Finset.card_le_card hyt.1
  have hy₂ := Finset.card_le_card hyt.2
  have hu₁ := Finset.card_le_card htu.1
  have hu₂ := Finset.card_le_card htu.2
  have eY : t.Y = y.Y := Finset.eq_of_subset_of_card_le hyt.1 (by omega)
  have eH : t.H = y.H := Finset.eq_of_subset_of_card_le hyt.2 (by omega)
  have hdup : Dup y.Y y.H := by
    by_contra nd
    have nd' : ¬ Dup t.Y t.H := by rwa [eY, eH]
    have ety := point_ext eY eH ((bit_false_of_not_dup nd').trans (bit_false_of_not_dup nd).symm)
    exact hny (ety ▸ ht)
  obtain ⟨i, hY, hH⟩ := hdup
  have hi : i ∈ z.H := hzy.2 (hH ▸ Finset.mem_singleton_self i)
  have hey : y = active i y.bit := point_ext hY hH rfl
  have het : t = active i t.bit := point_ext (eY.trans hY) (eH.trans hH) rfl
  have he : Sees z (endpoint i) :=
    ⟨Finset.singleton_subset_iff.mpr (z.active_le hi), Finset.empty_subset _⟩
  refine ⟨i, hi, hbox _ he ?_, ?_⟩
  · intro x hx hA w hw
    obtain rfl := endpoint_only hx
    obtain rfl := endpoint_only hw
    exact hA
  · intro heq
    have hny' : ¬ Sat V (active i y.bit) A := hey ▸ hny
    have ht' : Sat V (active i t.bit) A := het ▸ ht
    cases ey : y.bit <;> cases et : t.bit <;> simp only [ey] at hny' <;> simp only [et] at ht' <;> tauto

/-- Lemma 3, converse direction. -/
theorem marked_fails_grz {V : Model} {A : Formula} {i : ℕ} {b : Bool}
    (h : Marked (fun t => Sat V t A) i) (hf : ¬ Sat V (active i b) A) :
    ¬ Sat V (active i b) A.grz := by
  obtain ⟨c, hc⟩ := marked_surjective h true
  have ht := hc.mpr rfl
  intro hg
  apply hf (hg ?_)
  intro t hbt hbox
  rcases active_cone hbt with he | ha
  · exact he ▸ h.1
  · exact (hf (hbox _ (ha ▸ active_sees_active i _ c) ht _ (active_sees_active i c b))).elim

/-- The Grzegorczyk schema is valid on the passive (Medvedev) frames. -/
theorem grz_mem_Med (A : Formula) : A.grz ∈ Med := by
  intro V z hz
  by_contra hg
  obtain ⟨i, hi, _⟩ := grz_detect hg
  have he : z.H = ∅ := hz.resolve_left (by decide)
  simp [he] at hi

/-- A valuation for the three-point cone in Figure 1. -/
def figureOne : Model := fun _ t => t ≠ active 0 false

private theorem figureOne_marked : Marked (figureOne 0) 0 := by
  refine ⟨fun he => ?_, fun hiff => ?_⟩
  · have hh := congrArg Point.H he
    simp [endpoint, active] at hh
  · have htrue : figureOne 0 (active 0 true) := by
      intro he
      exact Bool.noConfusion (congrArg Point.bit he)
    exact hiff.mpr htrue rfl

theorem grz_atom_not_mem_L (p : ℕ) : (atom p).grz ∉ L := by
  intro hg
  have hh : Marked (fun t => Sat figureOne t (atom p)) 0 := figureOne_marked
  exact marked_fails_grz hh (b := false) (fun h => h rfl)
    (hg figureOne (active 0 false) (Or.inl rfl))

/-- The boxed antecedent of G(p) holds at the false copy in Figure 1. -/
theorem figureOne_box_theta (p : ℕ) : Sat figureOne (active 0 false) (atom p).theta.box := by
  have hm : Marked (fun t => Sat figureOne t (atom p)) 0 := figureOne_marked
  have hg := marked_fails_grz hm (b := false) (fun h => h rfl)
  by_contra hn
  exact hg (fun hb => (hn hb).elim)

/-- Substituting falsity for p makes the unboxed antecedent false at that copy. -/
theorem figureOne_false_substitution (p : ℕ) :
    ¬ Sat figureOne (active 0 false) ((atom p).theta.subst fun _ => bot) := by
  intro ht
  exact ht (fun _ _ hf => False.elim hf)

theorem figureOne_not_mckinsey : ¬ IsMcKinsey (Sat figureOne (active 0 false)) :=
  fun hm => figureOne_false_substitution 0 ((hm _).mp (figureOne_box_theta 0) _)

theorem grz_neg_atom_not_mem_L (p : ℕ) : (atom p).neg.grz ∉ L := by
  let V : Model := fun _ t => ¬ figureOne 0 t
  have hh : Marked (fun t => Sat V t (atom p).neg) 0 := by
    simpa [Marked, Sat, neg, V] using figureOne_marked
  intro hg
  have hf : ¬ Sat V (active 0 false) (atom p).neg := by
    simp [Sat, neg, V, figureOne]
  exact marked_fails_grz hh hf (hg V _ (Or.inl rfl))

/-- The formula H used for the explicit false substitution instance. -/
def separator (r : Formula) : Formula := disj (.box r.grz) r

theorem theta_separator_mem_L (r : Formula) : (separator r).theta ∈ L := by
  classical
  intro V z _ hbox
  by_contra hn
  have hnb : ¬ (∀ y, Sees z y → Sat V y r.grz) := fun h => hn ((sat_disj ..).mpr (Or.inl h))
  push Not at hnb
  obtain ⟨y, hzy, hgy⟩ := hnb
  obtain ⟨i, hi, hm⟩ := grz_detect hgy
  obtain ⟨f, hf⟩ := marked_surjective hm false
  obtain ⟨t, ht⟩ := marked_surjective hm true
  have hrf : ¬ Sat V (active i f) r := fun h => Bool.noConfusion (hf.mp h)
  have hrt : Sat V (active i t) (separator r) := (sat_disj ..).mpr (Or.inr (ht.mpr rfl))
  have hgf := marked_fails_grz hm hrf
  have hHf := hbox _ (hzy.trans (sees_active_of_mem hi t)) hrt _ (active_sees_active i t f)
  rcases (sat_disj ..).mp hHf with hb | hr
  · exact hgf (hb _ (Sees.refl _))
  · exact hrf hr

theorem explicit_false_instance {a : Assignment} {r : Formula}
    (hr : ¬ eval L a r) (hg : r.grz ∉ L) : ¬ eval L a (separator r).grz := by
  intro h
  have hH := h (theta_separator_mem_L r)
  exact ((eval_disj ..).mp hH).elim hg hr

/-- A false literal and a concrete false Grzegorczyk instance exist even on
the all-true assignment. -/
theorem explicit_false_literal_instance (a : Assignment) (p : ℕ) :
    ∃ r, (r = atom p ∨ r = (atom p).neg) ∧
      ¬ eval L a r ∧ ¬ eval L a (separator r).grz := by
  classical
  by_cases hp : a p
  · have h : ¬ eval L a (atom p).neg := fun hn => hn hp
    exact ⟨_, Or.inr rfl, h, explicit_false_instance h (grz_neg_atom_not_mem_L p)⟩
  · exact ⟨_, Or.inl rfl, hp, explicit_false_instance (r := atom p) hp (grz_atom_not_mem_L p)⟩

end McKinsey
