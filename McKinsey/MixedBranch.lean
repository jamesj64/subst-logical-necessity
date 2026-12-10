module

public import McKinsey.CycleDetector
public import McKinsey.JointOmission
public import McKinsey.SyntaxSupport

/-! Two incompatible accessible cones cannot sustain a guarded alternating cycle. -/

@[expose] public section
namespace McKinsey.MixedBranch
open Formula

abbrev Sub := ℕ → Formula

def comp (s t : Sub) : Sub := fun p => (s p).subst t

@[simp] theorem comp_id (s : Sub) : comp s atom = s := funext fun p => subst_id (s p)

theorem comp_assoc (s t u : Sub) : comp (comp s t) u = comp s (comp t u) :=
  funext fun p => subst_comp t u (s p)

def Holds (v : Formula → Prop) (s : Sub) (A : Formula) := v (A.subst s)

variable {v : Formula → Prop}

theorem box_iff (hm : IsMcKinsey v) (s : Sub) (A : Formula) :
    Holds v s A.box ↔ ∀ t, Holds v (comp s t) A := by
  change v (A.subst s).box ↔ _
  exact (hm _).trans (forall_congr' fun t => by rw [subst_comp]; rfl)

private theorem refl_box (hm : IsMcKinsey v) {s : Sub} {A : Formula}
    (h : Holds v s A.box) : Holds v s A := by
  simpa only [comp_id] using (box_iff hm s A).mp h atom

private theorem keep_box (hm : IsMcKinsey v) {s : Sub} {A : Formula}
    (h : Holds v s A.box) (t : Sub) : Holds v (comp s t) A.box :=
  (box_iff hm ..).mpr fun u => comp_assoc s t u ▸ (box_iff hm ..).mp h (comp t u)

private theorem neg_iff (hc : IsClassical v) (s : Sub) (A : Formula) :
    Holds v s A.neg ↔ ¬ Holds v s A := by simp [Holds, neg, subst, hc.2, hc.1]

private theorem conj_iff (hc : IsClassical v) (s : Sub) (A B : Formula) :
    Holds v s (conj A B) ↔ Holds v s A ∧ Holds v s B := by
  classical
  simp [Holds, conj, neg, subst, hc.2, hc.1]

private theorem disj_iff (hc : IsClassical v) (s : Sub) (A B : Formula) :
    Holds v s (disj A B) ↔ Holds v s A ∨ Holds v s B := by
  classical
  simp only [Holds, disj, neg, subst, hc.2, hc.1, imp_false]
  tauto

private theorem dia_iff (hc : IsClassical v) (hm : IsMcKinsey v) (s : Sub) (A : Formula) :
    Holds v s A.dia ↔ ∃ t, Holds v (comp s t) A := by
  classical
  simp [dia, neg_iff hc, box_iff hm]

private theorem agree_on_cone (hc : IsClassical v) (hm : IsMcKinsey v)
    (x y : Sub) (A : Formula)
    (h : ∀ t p, Holds v (comp x t) (atom p) ↔ Holds v (comp y t) (atom p)) :
    Holds v x A ↔ Holds v y A := by
  induction A generalizing x y with
  | atom p => simpa only [comp_id] using h atom p
  | bot => rfl
  | imp A B ihA ihB => exact (hc.2 ..).trans ((imp_congr (ihA _ _ h) (ihB _ _ h)).trans (hc.2 ..).symm)
  | box A ih =>
    rw [box_iff hm, box_iff hm]
    exact forall_congr' fun t => ih _ _ fun u p => by
      simpa only [comp_assoc] using h (comp t u) p

/-- The two witnesses have inaccessible opposite labels throughout their cones. -/
def exclusive (A B : Formula) : Formula :=
  conj (conj A B.neg.box).dia (conj B A.neg.box).dia

def leftGuard := (atom 0).box
def rightGuard := (atom 0).neg.box

/-- Reserve letter zero for the selector and retain a branch only in a cone
where that selector has a necessary truth value. All mixed atomic values are false. -/
def merge (l r : Sub) : Sub := fun p =>
  disj (conj leftGuard ((l p).shift 1)) (conj rightGuard ((r p).shift 1))

private def tail (t : Sub) : Sub := fun p => t (1+p)

private theorem exclusive_guards (hc : IsClassical v) (hm : IsMcKinsey v) (t : Sub)
    (hl : Holds v t leftGuard) (hr : Holds v t rightGuard) : False :=
  (neg_iff hc ..).mp (refl_box hm hr) (refl_box hm hl)

private theorem merge_atom (hc : IsClassical v) (l r t : Sub) (p : ℕ) :
    Holds v (comp (merge l r) t) (atom p) ↔
      (Holds v t leftGuard ∧ Holds v (comp l (tail t)) (atom p)) ∨
      (Holds v t rightGuard ∧ Holds v (comp r (tail t)) (atom p)) := by
  change Holds v t (disj _ _) ↔ _
  simp only [disj_iff hc, conj_iff hc]
  simp only [Holds, Formula.shift, subst_comp, comp, subst]
  rfl

private theorem tail_comp (s t : Sub) : tail (comp s t) = comp (tail s) t := rfl

private theorem merge_left (hc : IsClassical v) (hm : IsMcKinsey v) (l r s : Sub)
    (h : Holds v s leftGuard) (A : Formula) :
    Holds v (comp (merge l r) s) A ↔ Holds v (comp l (tail s)) A := by
  apply agree_on_cone hc hm
  intro t p
  rw [comp_assoc, merge_atom hc, comp_assoc, tail_comp]
  have hl : Holds v (comp s t) leftGuard := keep_box hm h t
  have hr : ¬Holds v (comp s t) rightGuard := exclusive_guards hc hm _ hl
  simp [hl, hr]

private theorem merge_right (hc : IsClassical v) (hm : IsMcKinsey v) (l r s : Sub)
    (h : Holds v s rightGuard) (A : Formula) :
    Holds v (comp (merge l r) s) A ↔ Holds v (comp r (tail s)) A := by
  apply agree_on_cone hc hm
  intro t p
  rw [comp_assoc, merge_atom hc, comp_assoc, tail_comp]
  have hr : Holds v (comp s t) rightGuard := keep_box hm h t
  have hl : ¬Holds v (comp s t) leftGuard := fun h' => exclusive_guards hc hm _ h' hr
  simp [hl, hr]

private noncomputable def pin (b : Prop) : Sub
  | 0 => truthConstant b
  | n+1 => atom n

private theorem pin_tail (b : Prop) (l : Sub) : comp l (tail (pin b)) = l := by
  have he : tail (pin b) = atom := funext fun p => by simp [tail, pin, Nat.one_add]
  rw [he, comp_id]

private theorem pin_left (hc : IsClassical v) (hm : IsMcKinsey v) :
    Holds v (pin True) leftGuard := by
  apply (box_iff hm ..).mpr
  intro t
  simp [Holds, comp, pin, truthConstant, subst, top, neg, hc.2]

private theorem pin_right (hc : IsClassical v) (hm : IsMcKinsey v) :
    Holds v (pin False) rightGuard := by
  apply (box_iff hm ..).mpr
  intro t
  simp [Holds, comp, pin, truthConstant, subst, neg, hc.2]

private theorem merged_exclusive (hc : IsClassical v) (hm : IsMcKinsey v) (l r : Sub)
    {A B : Formula} (hl : Holds v l (conj A B.neg.box)) (hr : Holds v r (conj B A.neg.box)) :
    Holds v (merge l r) (exclusive A B) := by
  apply (conj_iff hc ..).mpr
  constructor
  · apply (dia_iff hc hm ..).mpr
    refine ⟨pin True, (merge_left hc hm l r _ (pin_left hc hm) _).mpr ?_⟩
    simpa only [pin_tail] using hl
  · apply (dia_iff hc hm ..).mpr
    refine ⟨pin False, (merge_right hc hm l r _ (pin_right hc hm) _).mpr ?_⟩
    simpa only [pin_tail] using hr

private theorem exclusive_mixed (hc : IsClassical v) (hm : IsMcKinsey v) (l r s : Sub)
    {A B : Formula} (hl : Holds v l B.neg.box) (hr : Holds v r A.neg.box)
    (hg : Holds v (comp (merge l r) s) (exclusive A B)) (p : ℕ) :
    ¬Holds v (comp (merge l r) s) (atom p) := by
  have no_guard (x : Sub) (P Q : Formula) (h : Holds v x Q.neg.box)
      (pot : Holds v x (conj Q P.neg.box).dia) : False := by
    obtain ⟨t, ht⟩ := (dia_iff hc hm ..).mp pot
    exact (neg_iff hc ..).mp ((box_iff hm ..).mp h t) ((conj_iff hc ..).mp ht).1
  have nleft : ¬Holds v s leftGuard := by
    intro h
    have h' := (merge_left hc hm l r s h _).mp hg
    exact no_guard _ _ _ (keep_box hm hl _) ((conj_iff hc ..).mp h').2
  have nright : ¬Holds v s rightGuard := by
    intro h
    have h' := (merge_right hc hm l r s h _).mp hg
    exact no_guard _ _ _ (keep_box hm hr _) ((conj_iff hc ..).mp h').1
  simp [merge_atom hc, nleft, nright]

/-- Number of false outermost boxes, counting occurrences. -/
private noncomputable def boxRank (v : Formula → Prop) (s : Sub) : Formula → ℕ :=
  open Classical in
  fun A => match A with
  | .atom _ | .bot => 0
  | .imp B C => boxRank v s B + boxRank v s C
  | .box B => if Holds v s B.box then 0 else 1

private theorem boxRank_mono {v : Formula → Prop} (hm : IsMcKinsey v)
    (s t : Sub) (A : Formula) : boxRank v (comp s t) A ≤ boxRank v s A := by
  classical
  induction A with
  | atom | bot => simp [boxRank]
  | imp A B ihA ihB => exact Nat.add_le_add ihA ihB
  | box A ih =>
    have persist (h : Holds v s A.box) := keep_box hm h t
    by_cases h : Holds v s A.box
    · simp [boxRank, h, persist h]
    · simp [boxRank, h]
      split <;> decide

private theorem agree_of_boxRank_eq {v : Formula → Prop} (hc : IsClassical v) (hm : IsMcKinsey v)
    (s t : Sub) (same : ∀ p, Holds v s (atom p) ↔ Holds v (comp s t) (atom p))
    (A : Formula) (he : boxRank v (comp s t) A = boxRank v s A) :
    Holds v s A ↔ Holds v (comp s t) A := by
  classical
  induction A with
  | atom p => exact same p
  | bot => rfl
  | imp A B ihA ihB =>
    change v (imp (A.subst s) (B.subst s)) ↔
      v (imp (A.subst (comp s t)) (B.subst (comp s t)))
    rw [hc.2, hc.2]
    have ma := boxRank_mono hm s t A
    have mb := boxRank_mono hm s t B
    change boxRank v (comp s t) A + boxRank v (comp s t) B =
      boxRank v s A + boxRank v s B at he
    exact imp_congr (ihA (by omega)) (ihB (by omega))
  | box A ih =>
    by_cases h : Holds v s A.box <;> by_cases h' : Holds v (comp s t) A.box <;>
      simp_all [boxRank]

/-- Below a guarded state, choose a guarded successor beyond which agreeing on
atoms suffices for agreement on the specified formula at any guarded refinement. -/
theorem stable_in_guard {v : Formula → Prop} (hc : IsClassical v) (hm : IsMcKinsey v)
    (s : Sub) (q : Formula) (G : Sub → Prop) (hg : G s) :
    ∃ t, G (comp s t) ∧ ∀ u, G (comp (comp s t) u) →
      (∀ p, Holds v (comp s t) (atom p) ↔ Holds v (comp (comp s t) u) (atom p)) →
      (Holds v (comp s t) q ↔ Holds v (comp (comp s t) u) q) := by
  classical
  let P (n : ℕ) := ∃ t, G (comp s t) ∧ boxRank v (comp s t) q = n
  have hex : ∃ n, P n := ⟨_, atom, by simpa only [comp_id] using hg, rfl⟩
  obtain ⟨t, ht, hn⟩ := Nat.find_spec hex
  refine ⟨t, ht, fun u hu ha => agree_of_boxRank_eq hc hm _ _ ha _ ?_⟩
  apply Nat.le_antisymm (boxRank_mono hm ..)
  rw [hn]
  apply Nat.find_min' hex
  exact ⟨comp t u, (comp_assoc s t u) ▸ hu, congrArg (fun k => boxRank v k q) (comp_assoc s t u).symm⟩


private theorem no_exclusive_cycle (hc : IsClassical v) (hm : IsMcKinsey v)
    (A B q : Formula) : ¬v (cycleTest (exclusive A B) q) := by
  let J := exclusive A B
  let transition := imp J (conj (conj J q).dia (conj J q.neg).dia)
  intro h
  have hroot : Holds v atom (conj J transition.box) := by
    change v ((cycleTest (exclusive A B) q).subst atom)
    simpa only [subst_id] using h
  obtain ⟨hj, hall⟩ := (conj_iff hc ..).mp hroot
  obtain ⟨hleft, hright⟩ := (conj_iff hc ..).mp hj
  obtain ⟨l, hl⟩ := (dia_iff hc hm ..).mp hleft
  obtain ⟨r, hr⟩ := (dia_iff hc hm ..).mp hright
  have hL : Holds v l (conj A B.neg.box) := hl
  have hR : Holds v r (conj B A.neg.box) := hr
  let s := merge l r
  have hj' : Holds v s J := merged_exclusive hc hm l r hL hR
  obtain ⟨t, ht, stable⟩ := stable_in_guard hc hm s q (fun w => Holds v w J) hj'
  have step : Holds v (comp s t) transition := (box_iff hm ..).mp hall (comp s t)
  have moves := (hc.2 ..).mp step ht
  obtain ⟨yes, no⟩ := (conj_iff hc ..).mp moves
  obtain ⟨u, hu⟩ := (dia_iff hc hm ..).mp yes
  obtain ⟨w, hw⟩ := (dia_iff hc hm ..).mp no
  have mixed (k : Sub) (hk : Holds v (comp s k) J) (p : ℕ) :
      ¬Holds v (comp s k) (atom p) :=
    exclusive_mixed hc hm l r k ((conj_iff hc ..).mp hL).2 ((conj_iff hc ..).mp hR).2 hk p
  have fixed (k : Sub) (hk : Holds v (comp (comp s t) k) J) :
      Holds v (comp s t) q ↔ Holds v (comp (comp s t) k) q := by
    apply stable k hk
    intro p
    rw [comp_assoc] at hk ⊢
    exact iff_of_false (mixed t ht p) (mixed (comp t k) hk p)
  obtain ⟨hJU, hQ⟩ := (conj_iff hc ..).mp hu
  obtain ⟨hJW, hN⟩ := (conj_iff hc ..).mp hw
  exact (neg_iff hc ..).mp hN ((fixed w hJW).mp ((fixed u hJU).mpr hQ))

/-- The cycle guarded by two mutually exclusive accessible cones fails at every
classical McKinsey valuation, including after arbitrary modal substitutions. -/
theorem exclusive_cycle_neg_mem_ValM (A B q : Formula) :
    (cycleTest (exclusive A B) q).neg ∈ ValM := by
  intro v hc hm s
  apply (hc.2 ..).mpr
  intro h
  exact (no_exclusive_cycle hc hm (A.subst s) (B.subst s) (q.subst s) h).elim


/-- Attainable theories meet a finite set exactly when they contain the
disjunction of its boxes. -/
private theorem attained_meets_iff {v : Formula → Prop} (hc : IsClassical v)
    (hm : IsMcKinsey v) (S : Finset Formula) :
    anyOf S box ∈ boxedTheory v ↔ ∃ A ∈ S, A ∈ boxedTheory v := by
  constructor
  · intro h
    have hv : v (anyOf S box) := by simpa using (hm _).mp h atom
    have ev := (classical_determined hc) ▸ hv
    exact (eval_anyOf ..).mp ev
  · rintro ⟨A, hA, hmem⟩
    let hn := boxedTheory_normal hc hm
    have hi : imp A.box (anyOf S box) ∈ boxedTheory v := hn.taut fun w hw => by
      apply (hw.2 ..).mpr
      intro ha
      rw [classical_determined hw] at ha ⊢
      exact (eval_anyOf ..).mpr ⟨A, hA, ha⟩
    exact hn.mp (hn.nec hmem) hi

/-- To test the forward inclusion it suffices to omit two formulas at a time. -/
theorem external_subset_meta_iff_binary_omission :
    ValM ⊆ metaLogic ValM ↔ ∀ X Y : Formula, X ∉ ValM → Y ∉ ValM →
      ∃ v, IsClassical v ∧ IsMcKinsey v ∧ X ∉ boxedTheory v ∧ Y ∉ boxedTheory v := by
  classical
  rw [external_subset_meta_iff_joint_omission]
  constructor
  · intro joint X Y hX hY
    have outside : ∀ A ∈ ({X, Y} : Finset Formula), A ∉ ValM := by
      intro A h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> assumption
    obtain ⟨v, hc, hm, h⟩ := joint {X, Y} outside
    exact ⟨v, hc, hm, h _ (by simp), h _ (by simp)⟩
  · intro pair S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      let a : Assignment := fun _ => False
      exact ⟨eval Med a, eval_classical .., canonical_mckinsey false a, by simp⟩
    | insert X S _ ih =>
      intro outside
      obtain ⟨w, hc, hm, hmiss⟩ := ih fun A hA => outside A (Finset.mem_insert_of_mem hA)
      have hor : anyOf S box ∉ ValM := by
        intro h
        obtain ⟨A, ha, hv⟩ := (boxed_disjunction_mem_ValM_iff S).mp h w hc hm
        exact hmiss A ha hv
      obtain ⟨v, hc', hm', hx, hs⟩ := pair X (anyOf S box)
        (outside _ (Finset.mem_insert_self ..)) hor
      refine ⟨v, hc', hm', fun A hA => ?_⟩
      rcases Finset.mem_insert.mp hA with rfl | hA
      · exact hx
      · exact fun hv => hs ((attained_meets_iff hc' hm' S).mpr ⟨A, hA, hv⟩)

private theorem omitted_somewhere {X : Formula} (hx : X ∉ ValM) :
    ∃ v, IsClassical v ∧ IsMcKinsey v ∧ X ∉ boxedTheory v := by
  classical
  by_contra! hall
  exact hx (fun v hc hm => (hm X).mp (hall v hc hm))

private theorem boxed_at {X : Formula} (hc : IsClassical v) (hm : IsMcKinsey v)
    (h : X ∈ boxedTheory v) (s : Sub) : Holds v s X.box :=
  (boxedTheory_normal hc hm).sub s h

/-- Either witness for an incompatible pair supplies one of the two diamonds
of the branch guard at the external evaluation. -/
private theorem omitted_possibility (hc : IsClassical v) (hm : IsMcKinsey v)
    {X Y : Formula} (hx : X ∉ boxedTheory v) (hy : Y ∈ boxedTheory v) (a : Assignment) :
    eval ValM a (conj X.box.neg Y.box.neg.neg.box).dia := by
  intro h
  have hit := (neg_iff hc atom _).mp (h v hc hm atom)
  apply hit
  apply (conj_iff hc ..).mpr
  constructor
  · apply (neg_iff hc ..).mpr
    simpa only [Holds, subst_id] using (show ¬v X.box from hx)
  · apply (box_iff hm ..).mpr
    intro t
    exact (neg_iff hc ..).mpr fun hn => (neg_iff hc ..).mp hn (boxed_at hc hm hy _)

private theorem missing_branch (hc : IsClassical v) (hm : IsMcKinsey v)
    {X : Formula} (hx : X ∈ boxedTheory v) (B : Formula) (s : Sub) :
    ¬Holds v s (conj X.box.neg B).dia := by
  intro h
  obtain ⟨t, ht⟩ := (dia_iff hc hm ..).mp h
  exact (neg_iff hc ..).mp ((conj_iff hc ..).mp ht).1 (boxed_at hc hm hx _)

private theorem test_implies_pair (q : Formula)
    (test : (cycleTest (exclusive (atom 0) (atom 1)) q).neg ∈ metaLogic ValM)
    {X Y : Formula} (hx : X ∉ ValM) (hy : Y ∉ ValM) :
    ∃ v, IsClassical v ∧ IsMcKinsey v ∧ X ∉ boxedTheory v ∧ Y ∉ boxedTheory v := by
  classical
  by_contra misses
  have covers (w : Formula → Prop) (hc : IsClassical w) (hm : IsMcKinsey w) :
      X ∈ boxedTheory w ∨ Y ∈ boxedTheory w := by
    by_contra! h
    exact misses ⟨w, hc, hm, h⟩
  let a : Assignment := fun _ => False
  let J := exclusive X.box.neg Y.box.neg
  have at_root : eval ValM a J := by
    apply (eval_conj ..).mpr
    obtain ⟨w, hc, hm, hw⟩ := omitted_somewhere hx
    obtain ⟨z, hz, hz', hzy⟩ := omitted_somewhere hy
    exact ⟨omitted_possibility hc hm hw ((covers w hc hm).resolve_left hw) a,
      omitted_possibility hz hz' hzy ((covers z hz hz').resolve_right hzy) a⟩
  have absent (w : Formula → Prop) (hc : IsClassical w) (hm : IsMcKinsey w) (s : Sub) :
      ¬Holds w s J := by
    intro h
    obtain ⟨hP, hQ⟩ := (conj_iff hc ..).mp h
    rcases covers w hc hm with hX | hY
    · exact missing_branch hc hm hX _ s hP
    · exact missing_branch hc hm hY _ s hQ
  let t : Sub
    | 0 => X.box.neg
    | 1 => Y.box.neg
    | _ + 2 => bot
  let label := q.subst t
  have transition : imp J (conj (conj J label).dia (conj J label.neg).dia) ∈ ValM := by
    intro w hc hm s
    exact (hc.2 ..).mpr fun hj => (absent w hc hm s hj).elim
  have denied : ¬eval ValM a (cycleTest J label) :=
    test (eval ValM a) (eval_classical ..) rfl t
  exact denied ((eval_conj ..).mpr ⟨at_root, transition⟩)

/-- One guarded cycle tests the entire forward inclusion, with any fixed
choice of the alternating label. In particular the label can be falsity. -/
theorem external_subset_meta_iff_exclusive_cycle (q : Formula) :
    ValM ⊆ metaLogic ValM ↔
      (cycleTest (exclusive (atom 0) (atom 1)) q).neg ∈ metaLogic ValM := by
  refine ⟨fun h => h (exclusive_cycle_neg_mem_ValM (atom 0) (atom 1) q), fun h => ?_⟩
  exact external_subset_meta_iff_binary_omission.mpr fun _ _ => test_implies_pair q h

end McKinsey.MixedBranch
