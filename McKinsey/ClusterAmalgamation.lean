module

public import McKinsey.ClusterSize
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.Embedding

/-! Truth under the canonical valuation for all copy bounds. Disjoint finite
frames embed as successor-closed subframes of their disjoint vertex union. -/

@[expose] public section

namespace McKinsey.ClusterSize
open Formula

def boundLogic : Option ℕ → Logic
  | none => omegaStage
  | some k => stage k

def AllowedExtras {n q : ℕ} (bound : Option ℕ) (T : Finset (Fin n)) (extra : Fin n → Fin (q+1)) :
    Prop := match bound with
  | none => True
  | some k => ∀ i ∈ T, (extra i).val < k

theorem mem_boundLogic {bound : Option ℕ} {A : Formula} : A ∈ boundLogic bound ↔
    ∀ (n q : ℕ) (T : Finset (Fin n)) (extra : Fin n → Fin (q+1)), AllowedExtras bound T extra →
      ∀ V (z : World n q T extra), orderSat V z A := by
  cases bound with
  | some k => rfl
  | none => exact ⟨fun h n q T e _ => h n q T e, fun h n q T e => h n q T e trivial⟩

/-- Any true possibility is witnessed at a world of an allowed finite frame. -/
theorem eval_dia_boundLogic (bound : Option ℕ) (a : Assignment) (A : Formula) :
    eval (boundLogic bound) a A.dia ↔
      ∃ (n q : ℕ) (T : Finset (Fin n)) (extra : Fin n → Fin (q+1)),
        AllowedExtras bound T extra ∧ ∃ (V : ℕ → World n q T extra → Prop) (z : World n q T extra), orderSat V z A := by
  classical
  change (¬A.neg ∈ boundLogic bound) ↔ _
  rw [mem_boundLogic]
  simp only [neg, orderSat, not_forall, exists_prop, not_false_eq_true, and_true]

private theorem ord_subst {W : Type*} [LE W] (V : ℕ → W → Prop) (s : ℕ → Formula)
    (A : Formula) (x : W) : orderSat V x (A.subst s) ↔ orderSat (fun p y => orderSat V y (s p)) x A := by
  induction A generalizing x with
  | atom | bot => rfl
  | imp A B h g => exact imp_congr (h x) (g x)
  | box A h => simp only [subst, orderSat, h]

theorem boundLogic_normal (bound : Option ℕ) : IsNormal (boundLogic bound) where
  taut h := mem_boundLogic.mpr (fun _ _ _ _ _ V z => h (orderSat V z) ⟨id, fun _ _ => Iff.rfl⟩)
  K _ _ := mem_boundLogic.mpr (fun _ _ _ _ _ _ _ hi ha t ht => hi t ht (ha t ht))
  mp h hi := mem_boundLogic.mpr (fun n q T e ha V z =>
    mem_boundLogic.mp hi n q T e ha V z (mem_boundLogic.mp h n q T e ha V z))
  nec h := mem_boundLogic.mpr (fun n q T e ha V _ y _ => mem_boundLogic.mp h n q T e ha V y)
  sub s h := mem_boundLogic.mpr (fun n q T e ha V z =>
    (ord_subst _ _ _ _).mpr (mem_boundLogic.mp h n q T e ha (fun p y => orderSat V y (s p)) z))

structure Family (bound : Option ℕ) where
  n : ℕ
  q : ℕ
  T : Finset (Fin n)
  extra : Fin n → Fin (q+1)
  ok : AllowedExtras bound T extra

abbrev Family.Point {b : Option ℕ} (F : Family b) := World F.n F.q F.T F.extra

private theorem ext_world {b} {F : Family b} {x y : F.Point} (hv : x.vertices = y.vertices)
    (ha : x.active = y.active) (hc : x.copy.val = y.copy.val) : x = y := by
  cases x; cases y; congr 1
  exact Fin.ext hc

structure Inclusion {b} (F G : Family b) where
  f : Fin F.n ↪ Fin G.n
  T_le : F.T.map f ⊆ G.T
  q_le : F.q ≤ G.q
  extra_eq : ∀ i, (G.extra (f i)).val = (F.extra i).val

namespace Inclusion
variable {b : Option ℕ} {F G : Family b} (I : Inclusion F G)

def map (x : F.Point) : G.Point where
  vertices := x.vertices.map I.f
  active := x.active.map I.f
  nonempty := x.nonempty.map
  active_le := Finset.map_subset_map.mpr x.active_le
  allowed := (Finset.map_subset_map.mpr x.allowed).trans I.T_le
  copy := x.copy.castLE (Nat.succ_le_succ I.q_le)
  copy_ok := by
    intro hn
    obtain ⟨i, hv, ha, hc⟩ := x.copy_ok hn
    exact ⟨I.f i, by simp [hv], by simp [ha], by change x.copy.val ≤ (G.extra (I.f i)).val; rwa [I.extra_eq]⟩

private theorem injective : Function.Injective I.map := by
  intro x y he
  apply ext_world
  · exact Finset.map_injective I.f (congrArg World.vertices he)
  · exact Finset.map_injective I.f (congrArg World.active he)
  · exact congrArg (fun t => t.copy.val) he

private theorem le_iff (x y : F.Point) : I.map x ≤ I.map y ↔ x ≤ y := by
  change y.vertices.map I.f ⊆ x.vertices.map I.f ∧ y.active.map I.f ⊆ x.active.map I.f ↔ _
  simp only [Finset.map_subset_map]
  rfl

private theorem back {x : F.Point} {t : G.Point} (ht : I.map x ≤ t) :
    ∃ y : F.Point, x ≤ y ∧ I.map y = t := by
  classical
  let pre (S : Finset (Fin G.n)) := S.preimage I.f I.f.injective.injOn
  have reimage {S : Finset (Fin G.n)} {D : Finset (Fin F.n)} (hs : S ⊆ D.map I.f) :
      (pre S).map I.f = S := by
    ext j
    constructor
    · intro hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact Finset.mem_preimage.mp hi
    · intro hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (hs hj)
      exact Finset.mem_map.mpr ⟨i, Finset.mem_preimage.mpr hj, rfl⟩
  have eV := reimage ht.1
  have eH := reimage ht.2
  have uniqueCopy (hn : t.copy.val ≠ 0) : ∃ i : Fin F.n,
      pre t.vertices = {i} ∧ pre t.active = {i} ∧ t.copy.val ≤ (F.extra i).val := by
    obtain ⟨j, hv, ha, hc⟩ := t.copy_ok hn
    have hj : j ∈ t.vertices := by simp [hv]
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (ht.1 hj)
    refine ⟨i, Finset.map_injective I.f (eV.trans ?_), Finset.map_injective I.f (eH.trans ?_), ?_⟩
    · simpa using hv
    · simpa using ha
    · exact (I.extra_eq i) ▸ hc
  have hc : t.copy.val < F.q+1 := by
    by_cases h : t.copy.val = 0
    · omega
    · obtain ⟨i, _, _, hi⟩ := uniqueCopy h
      exact lt_of_le_of_lt hi (F.extra i).isLt
  let y : F.Point := {
    vertices := pre t.vertices
    active := pre t.active
    nonempty := Finset.map_nonempty.mp (eV ▸ t.nonempty)
    active_le := fun _ h => Finset.mem_preimage.mpr (t.active_le (Finset.mem_preimage.mp h))
    allowed := (Finset.preimage_subset ht.2).trans x.allowed
    copy := ⟨t.copy.val, hc⟩
    copy_ok := uniqueCopy }
  exact ⟨y, ⟨Finset.preimage_subset ht.1, Finset.preimage_subset ht.2⟩, ext_world eV eH rfl⟩

private theorem truth (V : ℕ → F.Point → Prop) (W : ℕ → G.Point → Prop)
    (hatom : ∀ p x, W p (I.map x) ↔ V p x) (A : Formula) (x : F.Point) :
    orderSat W (I.map x) A ↔ orderSat V x A := by
  induction A generalizing x with
  | atom p => exact hatom p x
  | bot => rfl
  | imp A B h g => exact imp_congr (h x) (g x)
  | box A h =>
    constructor
    · intro hall y hy
      exact (h y).mp (hall _ ((I.le_iff _ _).mpr hy))
    · intro hall t ht
      obtain ⟨y, hy, rfl⟩ := I.back ht
      exact (h y).mpr (hall y hy)

end Inclusion

namespace Family

variable {b : Option ℕ} (F G : Family b)

private def join : Family b where
  n := F.n + G.n
  q := F.q + G.q
  T := F.T.map (Fin.castAddEmb G.n) ∪ G.T.map (Fin.natAddEmb F.n)
  extra := Fin.append (fun i => (F.extra i).castLE (by omega))
    (fun i => (G.extra i).castLE (by omega))
  ok := by
    cases b with
    | none => trivial
    | some k =>
      intro i hi
      rcases Finset.mem_union.mp hi with hl | hr
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hl
        simpa [Fin.castAddEmb_apply] using F.ok u hu
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hr
        simpa using G.ok u hu

private def inl : Inclusion F (F.join G) where
  f := Fin.castAddEmb G.n
  T_le := Finset.subset_union_left
  q_le := Nat.le_add_right _ _
  extra_eq i := congrArg Fin.val (Fin.append_left _ _ i)

private def inr : Inclusion G (F.join G) where
  f := Fin.natAddEmb F.n
  T_le := Finset.subset_union_right
  q_le := Nat.le_add_left _ _
  extra_eq i := congrArg Fin.val (Fin.append_right _ _ i)

private theorem names_ne (i : Fin F.n) (j : Fin G.n) : (F.inl G).f i ≠ (F.inr G).f j := by
  intro he
  have hv := congrArg Fin.val he
  change i.val = F.n+j.val at hv
  have := i.isLt
  omega

private theorem subframes_disjoint (x : F.Point) (y : G.Point) :
    (F.inl G).map x ≠ (F.inr G).map y := by
  intro h
  obtain ⟨i, hi⟩ := x.nonempty
  have hi' : (F.inl G).f i ∈ ((F.inl G).map x).vertices := Finset.mem_map_of_mem _ hi
  rw [h] at hi'
  obtain ⟨j, _, he⟩ := Finset.mem_map.mp hi'
  exact F.names_ne G i j he.symm

private def root (x : F.Point) : (F.join G).Point where
  vertices := Finset.univ
  active := (F.join G).T
  nonempty := by
    obtain ⟨i, _⟩ := x.nonempty
    exact ⟨(F.inl G).f i, Finset.mem_univ _⟩
  active_le := Finset.subset_univ _
  allowed := fun _ h => h
  copy := 0
  copy_ok := by simp

private theorem sees_all (x : F.Point) (t : (F.join G).Point) : F.root G x ≤ t :=
  ⟨Finset.subset_univ _, t.allowed⟩

private theorem root_ne_left (x z : F.Point) (y : G.Point) : (F.inl G).map z ≠ F.root G x := by
  intro h
  obtain ⟨j, _⟩ := y.nonempty
  have hj : (F.inr G).f j ∈ (F.root G x).vertices := Finset.mem_univ _
  rw [← h] at hj
  obtain ⟨i, _, he⟩ := Finset.mem_map.mp hj
  exact F.names_ne G i j he

private theorem root_ne_right (x : F.Point) (z : G.Point) : (F.inr G).map z ≠ F.root G x := by
  intro h
  obtain ⟨i, _⟩ := x.nonempty
  have hi : (F.inl G).f i ∈ (F.root G x).vertices := Finset.mem_univ _
  rw [← h] at hi
  obtain ⟨j, _, he⟩ := Finset.mem_map.mp hi
  exact F.names_ne G i j he.symm

private def joinModel (V : ℕ → F.Point → Prop) (W : ℕ → G.Point → Prop) (a : Assignment)
    (x : F.Point) (p : ℕ) (t : (F.join G).Point) : Prop :=
  (∃ z, (F.inl G).map z = t ∧ V p z) ∨ (∃ z, (F.inr G).map z = t ∧ W p z) ∨
    (t = F.root G x ∧ a p)

private theorem join_left (V W a x p z) (y : G.Point) :
    F.joinModel G V W a x p ((F.inl G).map z) ↔ V p z := by
  constructor
  · rintro (⟨u, hu, hv⟩ | ⟨v, hv, _⟩ | ⟨he, _⟩)
    · exact (F.inl G).injective hu ▸ hv
    · exact (F.subframes_disjoint G _ _ hv.symm).elim
    · exact (F.root_ne_left G x z y he).elim
  · intro h
    exact Or.inl ⟨_, rfl, h⟩

private theorem join_right (V W a x p z) :
    F.joinModel G V W a x p ((F.inr G).map z) ↔ W p z := by
  constructor
  · rintro (⟨u, hu, _⟩ | ⟨v, hv, hw⟩ | ⟨he, _⟩)
    · exact (F.subframes_disjoint G _ _ hu).elim
    · exact (F.inr G).injective hv ▸ hw
    · exact (F.root_ne_right G x z he).elim
  · intro h
    exact Or.inr (Or.inl ⟨_, rfl, h⟩)

private theorem join_root (V W a x p) (y : G.Point) :
    F.joinModel G V W a x p (F.root G x) ↔ a p := by
  constructor
  · rintro (⟨u, hu, _⟩ | ⟨v, hv, _⟩ | ⟨_, ha⟩)
    · exact (F.root_ne_left G x u y hu).elim
    · exact (F.root_ne_right G x v hv).elim
    · exact ha
  · intro ha
    exact Or.inr (Or.inr ⟨rfl, ha⟩)

end Family

private theorem realize (bound : Option ℕ) (a : Assignment) (bs : List Formula) :
    ∃ (F : Family bound) (V : ℕ → F.Point → Prop) (z : F.Point),
      (∀ p, V p z ↔ a p) ∧
      ∀ B ∈ bs, B ∉ boundLogic bound → ∃ y, z ≤ y ∧ ¬ orderSat V y B := by
  classical
  induction bs with
  | nil =>
    let F : Family bound := ⟨1, 0, ∅, fun _ => 0, by cases bound <;> simp [AllowedExtras]⟩
    let z : F.Point := ⟨{0}, ∅, by simp, by simp, by simp, 0, by simp⟩
    exact ⟨F, fun p _ => a p, z, fun _ => Iff.rfl, by simp⟩
  | cons B bs ih =>
    obtain ⟨F, V, x, ha, hf⟩ := ih
    by_cases hB : B ∈ boundLogic bound
    · exact ⟨F, V, x, ha, fun C hC hn => hf C ((List.mem_cons.mp hC).resolve_left (fun he => hn (he ▸ hB))) hn⟩
    · rw [mem_boundLogic] at hB
      push Not at hB
      obtain ⟨n, q, T, extra, hok, W, y, hbad⟩ := hB
      let G : Family bound := ⟨n, q, T, extra, hok⟩
      refine ⟨F.join G, F.joinModel G V W a x, F.root G x, fun p => F.join_root G V W a x p y, ?_⟩
      intro C hC hn
      rcases List.mem_cons.mp hC with rfl | hC
      · refine ⟨(F.inr G).map y, F.sees_all G x _, fun h => hbad ?_⟩
        exact ((F.inr G).truth W _ (F.join_right G V W a x) _ _).mp h
      · obtain ⟨t, _, hbad'⟩ := hf C hC hn
        refine ⟨(F.inl G).map t, F.sees_all G x _, fun h => hbad' ?_⟩
        exact ((F.inl G).truth V _ (fun p s => F.join_left G V W a x p s y) _ _).mp h

private def outerBoxes : Formula → List Formula
  | .atom _ | .bot => []
  | .imp A B => outerBoxes A ++ outerBoxes B
  | .box A => [A]

private theorem rootAgreement {α : Type*} [LE α] (V : ℕ → α → Prop) (z : α)
    (Γ : Logic) (a : Assignment) (ha : ∀ p, V p z ↔ a p) (A : Formula)
    (hb : ∀ B ∈ outerBoxes A, orderSat V z B.box ↔ B ∈ Γ) :
    orderSat V z A ↔ eval Γ a A := by
  induction A with
  | atom p => exact ha p
  | bot => rfl
  | imp A B h g =>
    exact imp_congr (h fun C hc => hb C (List.mem_append_left _ hc))
      (g fun C hc => hb C (List.mem_append_right _ hc))
  | box B => exact hb B (by simp [outerBoxes])

/-- Simultaneously realize the prescribed atomic values and all invalid outer
boxes at the root of an allowed finite frame. Hence every validity is true
under the associated evaluation, also at the unrestricted finite limit. -/
theorem boundLogic_valid_eval (bound : Option ℕ) (a : Assignment) {A : Formula}
    (h : A ∈ boundLogic bound) : eval (boundLogic bound) a A := by
  classical
  obtain ⟨F, V, z, ha, hf⟩ := realize bound a (outerBoxes A)
  apply (rootAgreement V z _ _ ha A ?_).mp (mem_boundLogic.mp h _ _ _ _ F.ok V z)
  intro B hB
  constructor
  · intro hb
    by_contra hn
    obtain ⟨y, hy, hf'⟩ := hf B hB hn
    exact hf' (hb y hy)
  · intro hb y _
    exact mem_boundLogic.mp hb _ _ _ _ F.ok V y

end McKinsey.ClusterSize
