module

public import McKinsey.MixedBranch
public import McKinsey.Witness
public import McKinsey.UniformWitness

/-! Every attained boxed theory omitting Grzegorczyk is contained in the
two-copy stage. The coordinates are read in the substitution model itself. -/

@[expose] public section
namespace McKinsey.NonGrzBound
open Formula MixedBranch
noncomputable section
open Classical

variable {v : Formula → Prop}

private abbrev H := MixedBranch.Holds
private theorem hn (hc : IsClassical v) (s : Sub) (A : Formula) :
    H v s A.neg ↔ ¬ H v s A := by simp [H, Holds, neg, subst, hc.2, hc.1]
private theorem hcj (hc : IsClassical v) (s : Sub) (A B : Formula) :
    H v s (conj A B) ↔ H v s A ∧ H v s B := by
  simp [H, Holds, conj, neg, subst, hc.2, hc.1]
private theorem hdia (hc : IsClassical v) (hm : IsMcKinsey v) (s : Sub) (A : Formula) :
    H v s A.dia ↔ ∃ t, H v (comp s t) A := by
  simp [dia, hn hc, box_iff hm]
private theorem hdisj (hc : IsClassical v) (s : Sub) (S : Finset α) (f : α → Formula) :
    H v s (anyOf S f) ↔ ∃ i ∈ S, H v s (f i) := by
  have cc : IsClassical (H v s) := ⟨hc.1, fun _ _ => hc.2 ..⟩
  change (H v s) _ ↔ _
  rw [classical_determined cc]
  exact eval_anyOf ..
private theorem hconj (hc : IsClassical v) (s : Sub) (S : Finset α) (f : α → Formula) :
    H v s (allOf S f) ↔ ∀ i ∈ S, H v s (f i) := by
  have cc : IsClassical (H v s) := ⟨hc.1, fun _ _ => hc.2 ..⟩
  change (H v s) _ ↔ _
  rw [classical_determined cc]
  exact eval_allOf ..

/-- This test says that every Boolean grounding of the current substitution
lands in the given color cell. Its truth persists under specialization. -/
private def oneColor (E : Formula) := E.neg.box.dia.neg

private theorem oneColor_iff (hc : IsClassical v) (hm : IsMcKinsey v) (s : Sub) (E : Formula) :
    H v s (oneColor E) ↔ ∀ a, row a (E.subst s) := by
  change v (E.subst s).neg.box.dia.neg ↔ _
  simp [neg, hc.2, hc.1, diaBox_iff_row hc hm, row]

private def pureColor (X : Finset ℕ) (d i : ℕ) := oneColor (colorCell X d i)
private def color (X : Finset ℕ) (d : ℕ) (s : Sub) (a : Assignment) :=
  chooseColor X d (fun k => row a (s k))

private theorem pure_iff (hc : IsClassical v) (hm : IsMcKinsey v) (X d i s) :
    H v s (pureColor X d i) ↔ ∀ a, color X d s a = i := by
  simp only [pureColor, oneColor_iff hc hm, row_subst, row_cell, color]

private theorem color_comp (X d s t a) :
    color X d (comp s t) a = color X d s (fun k => row a (t k)) := by
  unfold color comp
  congr 1
  funext k
  exact propext (row_subst ..)

private theorem pure_keep (hc : IsClassical v) (hm : IsMcKinsey v) {X d i s}
    (h : H v s (pureColor X d i)) (u : Sub) : H v (comp s u) (pureColor X d i) :=
  (pure_iff hc hm ..).mpr fun a => (color_comp X d s u a).trans ((pure_iff hc hm ..).mp h _)

private def offset (X : Finset ℕ) := X.sup id + 2
private def tailAt (X : Finset ℕ) (s : Sub) : Sub := fun p => s (offset X + p)
private def pinAt (X : Finset ℕ) (i : ℕ) : Sub := fun p =>
  if p < offset X then truthConstant (p = i + 1) else atom (p - offset X)

private theorem pinTail (X i) : tailAt X (pinAt X i) = atom := by
  funext p
  simp [tailAt, pinAt]

private theorem pinColor {X : Finset ℕ} {d i : ℕ} (hi : i ∈ X) (_a : Assignment) :
    color X d (pinAt X i) _a = i := by
  apply chooseColor_pure hi
  intro j hj
  have hj' : j ≤ X.sup id := Finset.le_sup (f := id) hj
  have lt : j+1 < offset X := by unfold offset; omega
  simp [pinAt, lt]

/-- Keep an arm on its pure selector cone. Shifting the arm variables
lets a later substitution pin the selectors and recover the whole arm. -/
private def combine (Y : Finset ℕ) (d : ℕ) (u : ℕ → Sub) : Sub := fun p =>
  anyOf Y (fun i => conj (pureColor Y d i) ((u i p).shift (offset Y)))

private theorem agrees (hc : IsClassical v) (hm : IsMcKinsey v)
    (x y : Sub) (A : Formula)
    (h : ∀ s p, H v (comp x s) (atom p) ↔ H v (comp y s) (atom p)) :
    H v x A ↔ H v y A := by
  induction A generalizing x y with
  | atom p => simpa only [comp_id] using h atom p
  | bot => rfl
  | imp A B ha hb => exact (hc.2 ..).trans ((imp_congr (ha _ _ h) (hb _ _ h)).trans (hc.2 ..).symm)
  | box A ih =>
    change Holds v x A.box ↔ Holds v y A.box
    rw [box_iff hm, box_iff hm]
    exact forall_congr' fun t => ih _ _ fun u p => by
      simpa only [comp_assoc] using h (comp t u) p

private theorem combine_agrees (hc : IsClassical v) (hm : IsMcKinsey v) {Y d i s}
    (u : ℕ → Sub) (hi : i ∈ Y) (hs : H v s (pureColor Y d i)) (A : Formula) :
    H v (comp (combine Y d u) s) A ↔ H v (comp (u i) (tailAt Y s)) A := by
  apply agrees hc hm
  intro t p
  rw [comp_assoc, comp_assoc]
  change H v (comp s t) (anyOf Y _) ↔ _
  rw [hdisj hc]
  have hI := pure_keep hc hm hs t
  have shift_eq (j : ℕ) : H v (comp s t) ((u j p).shift (offset Y)) ↔
      H v (comp (u j) (comp (tailAt Y s) t)) (atom p) := by
    simp only [H, Holds, shift, subst_comp, comp, subst]
    rfl
  constructor
  · rintro ⟨j, _, hj⟩
    obtain ⟨hJ, hh⟩ := (hcj hc ..).mp hj
    have eq := ((pure_iff hc hm ..).mp hJ (fun _ => False)).symm.trans
      ((pure_iff hc hm ..).mp hI (fun _ => False))
    exact eq ▸ (shift_eq j).mp hh
  · exact fun h => ⟨i, hi, (hcj hc ..).mpr ⟨hI, (shift_eq i).mpr h⟩⟩

private theorem combine_pin (hc : IsClassical v) (hm : IsMcKinsey v) {Y d i}
    (u : ℕ → Sub) (hi : i ∈ Y) (A : Formula) :
    H v (comp (combine Y d u) (pinAt Y i)) A ↔ H v (u i) A := by
  simpa only [pinTail, comp_id] using
    combine_agrees hc hm u hi ((pure_iff hc hm ..).mpr (pinColor hi)) A

private theorem row_pureColor (Y d i) (a : Assignment) :
    row a (pureColor Y d i) ↔ chooseColor Y d a = i := by
  simp [pureColor, oneColor, dia, neg, row, row_cell]

private theorem combine_row (Y d u s a) (hd : d ∈ Y) (p : ℕ) :
    row a (comp (combine Y d u) s p) ↔
      row a ((u (color Y d s a) p).subst (tailAt Y s)) := by
  let b := fun k => row a (s k)
  rw [show comp (combine Y d u) s p = ((combine Y d u) p).subst s from rfl,
    row_subst]
  change row b (anyOf Y _) ↔ _
  rw [row_anyOf]
  have arm (j : ℕ) : row b (conj (pureColor Y d j) ((u j p).shift (offset Y))) ↔
      color Y d s a = j ∧ row a ((u j p).subst (tailAt Y s)) := by
    have hj := row_pureColor Y d j b
    have hshift : row b ((u j p).shift (offset Y)) ↔ row a ((u j p).subst (tailAt Y s)) := by
      simp only [shift, row_subst, row, b, tailAt]
    change (¬ (row b (pureColor Y d j) → ¬ row b ((u j p).shift (offset Y)))) ↔ _
    rw [not_imp, Classical.not_not, hj, hshift]
    rfl
  constructor
  · rintro ⟨j, _, hh⟩
    obtain ⟨eq, hr⟩ := (arm j).mp hh
    exact eq ▸ hr
  · exact fun h => ⟨_, chooseColor_mem hd b, (arm _).mpr ⟨rfl, h⟩⟩

private def vertices (r : Point) (s : Sub) :=
  rowImage r.Y (colorCell r.Y (defaultColor r)) s

private theorem mem_vertices (r : Point) (s : Sub) (i : ℕ) :
    i ∈ vertices r s ↔ ∃ a, color r.Y (defaultColor r) s a = i := by
  rw [vertices, mem_rowImage]
  simp only [row_subst, row_cell]
  exact ⟨fun h => h.2, fun ⟨a,h⟩ => ⟨h ▸ chooseColor_mem (defaultColor_mem r) _, a, h⟩⟩

private def cert (v : Formula → Prop) (r : Point) (g q : Formula) (s : Sub) (i : ℕ) :=
  H v s (pureColor r.Y (defaultColor r) i) ∧ H v s (cycleTest g q)

/-- An active color has a pure successor sustaining the guarded cycle. -/
private def marks (v : Formula → Prop) (r : Point) (g q : Formula) (s : Sub) :=
  r.H.filter fun i => ∃ u, cert v r g q (comp s u) i

private theorem listed {v r g q s i} (hc : IsClassical v) (hm : IsMcKinsey v)
    (h : i ∈ marks v r g q s) : i ∈ vertices r s := by
  obtain ⟨_, u, hh, _⟩ := Finset.mem_filter.mp h
  apply (mem_vertices ..).mpr
  refine ⟨fun k => row (fun _ => False) (u k), ?_⟩
  exact (color_comp ..).symm.trans ((pure_iff hc hm ..).mp hh (fun _ => False))

private def imagePoint (hc : IsClassical v) (hm : IsMcKinsey v)
    (r : Point) (g q : Formula) (s : Sub) : Point where
  Y := vertices r s
  H := marks v r g q s
  nonempty := rowImage_nonempty (rowPartition_colorCell (defaultColor_mem r)) s
  active_le := fun _ => listed hc hm
  bit := decide (Dup (vertices r s) (marks v r g q s) ∧ H v s q)
  bit_ok h := (of_decide_eq_true h).1

private theorem in_range (hc : IsClassical v) (hm : IsMcKinsey v) (r g q s) :
    Sees r (imagePoint hc hm r g q s) :=
  ⟨fun _ h => (mem_rowImage.mp h).1, fun _ h => (Finset.mem_filter.mp h).1⟩

private theorem forth (hc : IsClassical v) (hm : IsMcKinsey v) (r g q s t) :
    Sees (imagePoint hc hm r g q s) (imagePoint hc hm r g q (comp s t)) := by
  refine ⟨rowImage_mono .., fun i hi => ?_⟩
  obtain ⟨hi, u, hu⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hi, comp t u, comp_assoc s t u ▸ hu⟩

private theorem ground_comp (a : Assignment) (t : Sub) :
    comp (fun p => truthConstant (a p)) t = (fun p => truthConstant (a p)) :=
  funext fun p => subst_truthConstant (a p) t

private theorem ground_color (r : Point) (s : Sub) (a b : Assignment) :
    color r.Y (defaultColor r) (comp s (fun p => truthConstant (a p))) b =
      color r.Y (defaultColor r) s a := by
  rw [color_comp]
  have he : (fun p => row b (truthConstant (a p))) = a :=
    funext fun p => propext (row_truthConstant ..)
  rw [he]

private theorem no_ground_cycle (hc : IsClassical v) (hm : IsMcKinsey v)
    (a : Assignment) (s : Sub) (g q : Formula) (t : Sub) :
    ¬H v (comp (comp s (fun p => truthConstant (a p))) t) (cycleTest g q) := by
  rw [comp_assoc, ground_comp]
  change ¬v ((cycleTest g q).subst _)
  unfold comp
  rw [← subst_comp, grounded_row hc hm]
  simp [cycleTest, conj, neg, dia, subst, row]
  tauto

private theorem cycle_colors (hc : IsClassical v) (hm : IsMcKinsey v) {s : Sub} {g q : Formula}
    (h : H v s (cycleTest g q)) (b : Bool) :
    ∃ u, H v (comp s u) (cycleTest g q) ∧ (H v (comp s u) q ↔ b = true) := by
  let T := imp g (conj (conj g q).dia (conj g q.neg).dia)
  obtain ⟨hg, hall⟩ := (hcj hc s g T.box).mp h
  have tr : H v s T := by simpa only [comp_id] using (box_iff hm s T).mp hall atom
  have both := (hcj hc ..).mp ((hc.2 ..).mp tr hg)
  have inherited (u : Sub) (hz : H v (comp s u) g) : H v (comp s u) (cycleTest g q) := by
    apply (hcj hc ..).mpr
    exact ⟨hz, (box_iff hm ..).mpr fun w => comp_assoc s u w ▸ (box_iff hm ..).mp hall _⟩
  cases b with
  | false =>
    obtain ⟨u, hu⟩ := (hdia hc hm ..).mp both.2
    obtain ⟨hG, hQ⟩ := (hcj hc ..).mp hu
    exact ⟨u, inherited _ hG, iff_of_false ((hn hc ..).mp hQ) Bool.false_ne_true⟩
  | true =>
    obtain ⟨u, hu⟩ := (hdia hc hm ..).mp both.1
    obtain ⟨hG, hQ⟩ := (hcj hc ..).mp hu
    exact ⟨u, inherited _ hG, iff_of_true hQ rfl⟩

private theorem single_point (hc : IsClassical v) (hm : IsMcKinsey v)
    {r g q s i} (hi : i ∈ r.H) (h : cert v r g q s i)
    (b : Bool) : ∃ u, imagePoint hc hm r g q (comp s u) = active i b := by
  obtain ⟨u, hcy, hbit⟩ := cycle_colors hc hm h.2 b
  have hp := pure_keep hc hm h.1 u
  have hv : vertices r (comp s u) = {i} := by
    ext j
    rw [mem_vertices, Finset.mem_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      exact (pure_iff hc hm ..).mp hp a
    · rintro rfl
      exact ⟨_, (pure_iff hc hm ..).mp hp (fun _ => False)⟩
  have hmk : marks v r g q (comp s u) = {i} := by
    apply Finset.Subset.antisymm
    · intro j hj
      exact hv ▸ listed hc hm hj
    · apply Finset.singleton_subset_iff.mpr
      exact Finset.mem_filter.mpr ⟨hi, atom, by simpa only [comp_id, cert] using And.intro hp hcy⟩
  refine ⟨u, point_ext (t := active i b) hv hmk ?_⟩
  change decide (Dup _ _ ∧ _) = b
  rw [hv, hmk]
  have hd : Dup {i} {i} := ⟨i, rfl, rfl⟩
  cases b <;> simp_all

private theorem prefixed_agree (hc : IsClassical v) (hm : IsMcKinsey v) {Y d i t}
    (s : Sub) (u : ℕ → Sub) (hi : i ∈ Y) (ht : H v t (pureColor Y d i)) (A : Formula) :
    H v (comp (comp s (combine Y d u)) t) A ↔ H v (comp (comp s (u i)) (tailAt Y t)) A := by
  rw [comp_assoc, comp_assoc]
  have h := combine_agrees hc hm u hi ht (A.subst s)
  change v ((A.subst s).subst _) ↔ v ((A.subst s).subst _) at h
  rw [subst_comp, subst_comp] at h
  exact h

/-- If arm i has only original color i, the merged model reads the original
color and the selector color identically on each Boolean row. -/
private theorem colors_sync {r : Point} {Y : Finset ℕ} {d : ℕ} (s : Sub) (u : ℕ → Sub)
    (hd : d ∈ Y)
    (one : ∀ i ∈ Y, ∀ a, color r.Y (defaultColor r) (comp s (u i)) a = i)
    (t : Sub) (a : Assignment) :
    color r.Y (defaultColor r) (comp (comp s (combine Y d u)) t) a = color Y d t a := by
  let i := color Y d t a
  have hi : i ∈ Y := chooseColor_mem hd _
  have same : (fun p => row a (comp (combine Y d u) t p)) =
      (fun p => row (fun k => row a ((tailAt Y t) k)) (u i p)) := by
    funext p
    apply propext
    exact (combine_row Y d u t a hd p).trans (row_subst ..)
  rw [comp_assoc, color_comp, same, ← color_comp]
  exact one i hi _

/-- Reach any requested pair of vertex and active sets. Keep a guarded
cycle on the requested active arms and ground the remaining arms. Color
agreement forces every later pure original color onto its selector arm. -/
private theorem bag_back (hc : IsClassical v) (hm : IsMcKinsey v) {r : Point} {g q s}
    (y : Point) (le : Sees (imagePoint hc hm r g q s) y) :
    ∃ t, vertices r (comp s t) = y.Y ∧ marks v r g q (comp s t) = y.H := by
  obtain ⟨d, hd⟩ := y.nonempty
  have chooseArm (i : ℕ) (hi : i ∈ y.Y) :
      ∃ u, H v (comp s u) (pureColor r.Y (defaultColor r) i) ∧
       (i ∈ y.H → H v (comp s u) (cycleTest g q)) ∧
       (i ∉ y.H → ∀ t, ¬H v (comp (comp s u) t) (cycleTest g q)) := by
    by_cases mark : i ∈ y.H
    · obtain ⟨_, u, hp, hcy⟩ := Finset.mem_filter.mp (le.2 mark)
      exact ⟨u, hp, fun _ => hcy, fun no => (no mark).elim⟩
    · obtain ⟨a, ha⟩ := (mem_vertices ..).mp (le.1 hi)
      exact ⟨fun p => truthConstant (a p),
        (pure_iff hc hm ..).mpr (fun b => (ground_color r s a b).trans ha),
        fun ih => (mark ih).elim, fun _ => no_ground_cycle hc hm a s g q⟩
  let _ : Nonempty Sub := ⟨atom⟩
  choose! u hu using chooseArm
  let b := combine y.Y d u
  have sync := colors_sync (r := r) s u hd (fun i hi => (pure_iff hc hm ..).mp (hu i hi).1)
  have agree (i) (hi : i ∈ y.Y) (A : Formula) :
      H v (comp (comp s b) (pinAt y.Y i)) A ↔ H v (comp s (u i)) A := by
    simpa only [pinTail, comp_id] using
      prefixed_agree hc hm s u hi ((pure_iff hc hm ..).mpr (pinColor hi)) A
  refine ⟨b, ?_, ?_⟩
  · ext i
    rw [mem_vertices]
    constructor
    · rintro ⟨a, ha⟩
      have ref := sync atom a
      simp only [comp_id] at ref
      exact (ref.symm.trans ha) ▸ chooseColor_mem hd _
    · intro hi
      obtain ⟨a, ha⟩ : ∃ a, color r.Y (defaultColor r) (comp (comp s b) (pinAt y.Y i)) a = i :=
        ⟨fun _ => False, (sync _ _).trans (pinColor hi _)⟩
      exact ⟨_, (color_comp ..).symm.trans ha⟩
  · ext i
    constructor
    · intro h
      obtain ⟨_, t, hp, hcy⟩ := Finset.mem_filter.mp h
      have pureSel : ∀ a, color y.Y d t a = i :=
        fun a => (sync t a).symm.trans ((pure_iff hc hm ..).mp hp a)
      have hi : i ∈ y.Y := pureSel (fun _ => False) ▸ chooseColor_mem hd _
      have hcy' := (prefixed_agree hc hm s u hi ((pure_iff hc hm ..).mpr pureSel) _).mp hcy
      exact Classical.byContradiction (fun hm' => (hu i hi).2.2 hm' _ hcy')
    · intro hi
      have hy := y.active_le hi
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (le.2 hi)).1, pinAt y.Y i, ?_⟩
      exact ⟨(agree i hy _).mpr (hu i hy).1, (agree i hy _).mpr ((hu i hy).2.1 hi)⟩

private theorem back (hc : IsClassical v) (hm : IsMcKinsey v) {r : Point} {g q s}
    (y : Point) (le : Sees (imagePoint hc hm r g q s) y) :
    ∃ t, imagePoint hc hm r g q (comp s t) = y := by
  by_cases hd : Dup y.Y y.H
  · obtain ⟨i, hY, hH⟩ := hd
    have hi : i ∈ y.H := by simp [hH]
    obtain ⟨hr, u, hu⟩ := Finset.mem_filter.mp (le.2 hi)
    obtain ⟨t, ht⟩ := single_point hc hm hr hu y.bit
    refine ⟨comp u t, ?_⟩
    rw [← comp_assoc, ht]
    exact point_ext hY.symm hH.symm rfl
  · obtain ⟨t, hY, hH⟩ := bag_back hc hm y le
    refine ⟨t, point_ext hY hH ?_⟩
    change decide (Dup _ _ ∧ _) = y.bit
    rw [hY, hH]
    exact (by simp [hd] : decide (Dup y.Y y.H ∧ H v (comp s t) q) = false).trans
      (Bool.eq_false_iff.mpr (fun h => hd (y.bit_ok h))).symm

private def vertexTest (r : Point) (i : ℕ) :=
  (colorCell r.Y (defaultColor r) i).box.dia

private def markTest (r : Point) (g q : Formula) (i : ℕ) :=
  (conj (pureColor r.Y (defaultColor r) i) (cycleTest g q)).dia

private theorem vertexTest_iff (hc : IsClassical v) (hm : IsMcKinsey v) (r s i) :
    H v s (vertexTest r i) ↔ i ∈ vertices r s := by
  rw [mem_vertices]
  change v ((colorCell r.Y (defaultColor r) i).subst s).box.dia ↔ _
  simp only [diaBox_iff_row hc hm, row_subst, row_cell, color]

private theorem markTest_iff (hc : IsClassical v) (hm : IsMcKinsey v) (r g q s i)
    (hi : i ∈ r.H) : H v s (markTest r g q i) ↔ i ∈ marks v r g q s := by
  rw [markTest, hdia hc hm]
  constructor
  · rintro ⟨u, h⟩
    exact Finset.mem_filter.mpr ⟨hi, u, (hcj hc ..).mp h⟩
  · intro h
    obtain ⟨_, u, hh⟩ := Finset.mem_filter.mp h
    exact ⟨u, (hcj hc ..).mpr hh⟩

private def signedTest (b : Prop) (A : Formula) := if b then A else A.neg

private theorem signedTest_iff (hc : IsClassical v) (s : Sub) (b : Prop) (A : Formula) :
    H v s (signedTest b A) ↔ (H v s A ↔ b) := by
  by_cases h : b <;> simp [signedTest, h, hn hc]

private def imageFiber (r : Point) (g q : Formula) (y : Point) :=
  conj (allOf r.Y fun i => signedTest (i ∈ y.Y) (vertexTest r i))
    (conj (allOf r.H fun i => signedTest (i ∈ y.H) (markTest r g q i))
      (if Dup y.Y y.H then signedTest (y.bit = true) q else top))

private theorem fiber_iff (hc : IsClassical v) (hm : IsMcKinsey v) {r g q y}
    (hy : Sees r y) (s : Sub) :
    H v s (imageFiber r g q y) ↔ imagePoint hc hm r g q s = y := by
  let x := imagePoint hc hm r g q s
  have topH : H v s top := (hc.2 ..).mpr id
  have coord (Z X Y : Finset ℕ) (hX : X ⊆ Z) (hY : Y ⊆ Z) :
      (∀ i ∈ Z, i ∈ X ↔ i ∈ Y) ↔ X = Y := by
    refine ⟨fun h => Finset.ext fun i => ?_, fun eq _ _ => eq ▸ Iff.rfl⟩
    exact ⟨fun p => (h i (hX p)).mp p, fun p => (h i (hY p)).mpr p⟩
  have vr := in_range hc hm r g q s
  have vbits : H v s (allOf r.Y fun i => signedTest (i ∈ y.Y) (vertexTest r i)) ↔ x.Y = y.Y := by
    simp only [hconj hc, signedTest_iff hc, vertexTest_iff hc hm]
    exact coord _ _ _ vr.1 hy.1
  have mbits : H v s (allOf r.H fun i => signedTest (i ∈ y.H) (markTest r g q i)) ↔ x.H = y.H := by
    simp only [hconj hc, signedTest_iff hc]
    refine (forall_congr' fun i => forall_congr' fun hi => iff_congr (markTest_iff hc hm r g q s i hi) Iff.rfl).trans ?_
    exact coord _ _ _ vr.2 hy.2
  simp only [imageFiber, hcj hc, vbits, mbits]
  constructor
  · rintro ⟨hY, hH, b⟩
    apply point_ext hY hH
    change decide (Dup x.Y x.H ∧ H v s q) = y.bit
    rw [hY, hH]
    by_cases dup : Dup y.Y y.H
    · rw [ite_eq_left dup, signedTest_iff hc] at b
      cases hby : y.bit <;> simp_all
    · simp [dup, Bool.eq_false_iff.mpr (fun h => dup (y.bit_ok h))]
  · rintro rfl
    refine ⟨rfl, rfl, ?_⟩
    by_cases dup : Dup x.Y x.H
    · rw [ite_eq_left dup, signedTest_iff hc]
      change H v s q ↔ decide (Dup x.Y x.H ∧ H v s q) = true
      simp [dup]
    · rw [ite_eq_right dup]
      exact topH

private theorem shift_pin (r : Point) (i : ℕ) (F : Formula) :
    (F.shift (offset r.Y)).subst (pinAt r.Y i) = F := by
  simp only [shift, subst_comp, subst]
  exact (congrArg (fun s => F.subst s) (pinTail r.Y i)).trans (subst_id _)

private theorem full_coordinates (hc : IsClassical v) (hm : IsMcKinsey v) (r : Point)
    {g q : Formula} (cy : v (cycleTest g q)) :
    Sees (imagePoint hc hm r (g.shift (offset r.Y)) (q.shift (offset r.Y)) atom) r := by
  constructor
  · intro i hi
    apply (mem_vertices ..).mpr
    refine ⟨fun k => k = i+1, chooseColor_pure hi ?_⟩
    intro j _
    simp [row]
  · intro i hi
    have hp : H v (pinAt r.Y i) (pureColor r.Y (defaultColor r) i) :=
      (pure_iff hc hm ..).mpr (pinColor (r.active_le hi))
    refine Finset.mem_filter.mpr ⟨hi, pinAt r.Y i, hp, ?_⟩
    change v ((cycleTest (g.shift (offset r.Y)) (q.shift (offset r.Y))).subst (pinAt r.Y i))
    simpa only [cycleTest, conj, neg, dia, subst, shift_pin] using cy

/-- Omitting Grzegorczyk makes a guarded two-color detector true. This does
not assert that the two labels occur at mutually accessible substitutions. -/
theorem native_cycle_of_omitted_grz {v : Formula → Prop}
    (hc : IsClassical v) (hm : IsMcKinsey v) {p : ℕ}
    (omits : (atom p).grz ∉ boxedTheory v) :
    ∃ guard label : Formula, v (cycleTest guard label) := by
  classical
  obtain ⟨r, _, _, uniform⟩ :=
    UniformWitness.universal_depth_three_instance_of_ne (atoms v) p (p + 1) (by omega)
  let H := UniformWitness.cycleSeparator (atom (p + 1)) r
  have fails : ¬v H.grz := fun h => omits ((uniform v hc hm rfl).2.mp h)
  have noH : ¬v H := fun h => fails ((hc.2 ..).mpr (fun _ => h))
  have noBox : ¬ v (cycleTest (atom (p + 1)) r).neg.box := by
    intro h
    apply noH
    exact (hc.2 ..).mpr fun negBox => (hc.1 ((hc.2 ..).mp negBox h)).elim
  obtain ⟨s, hn⟩ : ∃ s, ¬v (((cycleTest (atom (p + 1)) r).neg).subst s) := by
    by_contra! h
    exact noBox ((hm _).mpr h)
  refine ⟨s (p + 1), r.subst s, ?_⟩
  by_contra h
  exact hn ((hc.2 ..).mpr (fun yes => (h yes).elim))

private theorem eval_reversible_subst {Γ : Logic} (normal : IsNormal Γ) (b : Prop)
    (r u : Sub) (A : Formula) (h : (A.subst r).subst u = A) :
    eval Γ (fun _ => b) (A.subst r) ↔ eval Γ (fun _ => b) A := by
  induction A with
  | atom p =>
    -- A substitution that can be taken back to a letter must itself be a letter.
    change (r p).subst u = atom p at h
    change eval Γ (fun _ => b) (r p) ↔ b
    cases hr : r p <;> simp_all [subst, eval]
  | bot => rfl
  | imp A B ihA ihB =>
    obtain ⟨ha, hb⟩ := Formula.imp.inj h
    exact imp_congr (ihA ha) (ihB hb)
  | box A _ =>
    have ha := Formula.box.inj h
    change A.subst r ∈ Γ ↔ A ∈ Γ
    exact ⟨fun hs => ha ▸ normal.sub u hs, normal.sub r⟩

/-- At a uniform atomic assignment, mutually accessible substitutions in
the canonical substitution model agree on every formula. -/
theorem holds_iff_of_mutual_extension {Γ : Logic} (normal : IsNormal Γ) (b : Prop)
    {s t : Sub} (hst : ∃ r, comp s r = t) (hts : ∃ u, comp t u = s) (A : Formula) :
    Holds (eval Γ (fun _ => b)) s A ↔ Holds (eval Γ (fun _ => b)) t A := by
  obtain ⟨r, hr⟩ := hst
  obtain ⟨u, hu⟩ := hts
  have forward : (A.subst s).subst r = A.subst t := by
    rw [subst_comp]
    exact congrArg A.subst hr
  have back : (A.subst t).subst u = A.subst s := by
    rw [subst_comp]
    exact congrArg A.subst hu
  change eval Γ (fun _ => b) (A.subst s) ↔ eval Γ (fun _ => b) (A.subst t)
  rw [← forward]
  exact (eval_reversible_subst normal b r u _ (forward ▸ back)).symm

/-- The all-true two-copy valuation realizes a guarded detector, but no
formula distinguishes two mutually accessible worlds of its substitution model. -/
theorem detector_without_distinguishable_cluster :
    let v := eval L (fun _ => True)
    IsMcKinsey v ∧ (atom 0).grz ∉ boxedTheory v ∧
      (∃ guard label : Formula, v (cycleTest guard label)) ∧
      ∀ (s t : Sub), (∃ r, comp s r = t) → (∃ u, comp t u = s) →
        ∀ A, Holds v s A ↔ Holds v t A := by
  let a : Assignment := fun _ => True
  have hm := canonical_mckinsey true a
  have omits : (atom 0).grz ∉ boxedTheory (eval L a) := grz_atom_not_mem_L 0
  exact ⟨hm, omits, native_cycle_of_omitted_grz (eval_classical L a) hm omits,
    fun _ _ hst hts => holds_iff_of_mutual_extension (theory_normal true) True hst hts⟩

/-- Exact definable fibers pull every valuation on the finite target back
through the substitution model, including through nested boxes. -/
private theorem point_transfer (hc : IsClassical v) (hm : IsMcKinsey v)
    (r : Point) (V : Model) (g q : Formula) :
    ∃ σ : Sub, ∀ s A, H v s (A.subst σ) ↔ Sat V (imagePoint hc hm r g q s) A := by
  let f := imagePoint hc hm r g q
  let σ : Sub := fun p => anyOf ((conePoints r).filter (V p)) (imageFiber r g q)
  refine ⟨σ, fun s A => ?_⟩
  induction A generalizing s with
  | atom p =>
    change H v s (anyOf _ _) ↔ V p (f s)
    rw [hdisj hc]
    constructor
    · rintro ⟨y, hy, hh⟩
      obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hy
      have he : f s = y := (fiber_iff hc hm (mem_conePoints.mp hr) s).mp hh
      rw [he]
      exact hp
    · intro hp
      have hr := in_range hc hm r g q s
      exact ⟨f s, Finset.mem_filter.mpr ⟨mem_conePoints.mpr hr, hp⟩,
        (fiber_iff hc hm hr s).mpr rfl⟩
  | bot => exact iff_false_intro hc.1
  | imp A B ihA ihB => exact (hc.2 ..).trans (imp_congr (ihA s) (ihB s))
  | box A ih =>
    change Holds v s (A.subst σ).box ↔ ∀ y, Sees (f s) y → Sat V y A
    rw [box_iff hm]
    constructor
    · intro hall y hy
      obtain ⟨u, hu⟩ := back hc hm y hy
      exact hu ▸ (ih _).mp (hall u)
    · exact fun hall u => (ih _).mpr (hall _ (forth hc hm r g q s u))

/-- Omitting the Grzegorczyk axiom makes the entire two-copy stage an
upper bound on an attainable boxed theory. -/
theorem boxed_subset_two_copy_of_omits_grz {v : Formula → Prop}
    (hc : IsClassical v) (hm : IsMcKinsey v) {p : ℕ}
    (omits : (atom p).grz ∉ boxedTheory v) : boxedTheory v ⊆ L := by
  obtain ⟨g, q, cy⟩ := native_cycle_of_omitted_grz hc hm omits
  intro A hA V r _
  let g' := g.shift (offset r.Y)
  let q' := q.shift (offset r.Y)
  obtain ⟨σ, transfer⟩ := point_transfer hc hm r V g' q'
  obtain ⟨s, hs⟩ := back hc hm r (full_coordinates hc hm r cy)
  have htrue := (hm A).mp hA (comp σ (comp atom s))
  have atPoint := (transfer (comp atom s) A).mp (by
    change v ((A.subst σ).subst _)
    rw [subst_comp]
    exact htrue)
  exact hs ▸ atPoint

theorem boxed_subset_two_copy_iff {v : Formula → Prop}
    (hc : IsClassical v) (hm : IsMcKinsey v) (p : ℕ) :
    boxedTheory v ⊆ L ↔ (atom p).grz ∉ boxedTheory v :=
  ⟨fun sub hg => grz_atom_not_mem_L p (sub hg), boxed_subset_two_copy_of_omits_grz hc hm⟩

/-- For each atomic assignment L is the greatest attainable theory omitting
Grzegorczyk, attained by the paper's two-copy valuation itself. -/
theorem greatest_nonGrz_attainable (a : Assignment) (p : ℕ) :
    IsGreatest {Γ : Logic | Γ ∈ attainable a ∧ (atom p).grz ∉ Γ} L := by
  refine ⟨⟨⟨eval L a, ⟨eval_classical .., canonical_mckinsey true _, rfl⟩, rfl⟩,
    grz_atom_not_mem_L p⟩, ?_⟩
  rintro Γ ⟨⟨v, hv, rfl⟩, hg⟩
  exact boxed_subset_two_copy_of_omits_grz hv.1 hv.2.1 hg

end
end McKinsey.NonGrzBound
