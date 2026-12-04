module
public import McKinsey.EdgeComparison

/-! Finite edge-cluster frames and an exact local description of their modal
cycle detector. Different edges may share vertices. -/
@[expose] public section
namespace McKinsey.EdgeComparison.Edge
open Formula ClusterSize

abbrev Pair (n : ℕ) := {a : Finset (Fin n) // a.card = 2}
structure World (n : ℕ) (E : Finset (Pair n)) where
  verts : Finset (Fin n)
  active : Finset (Pair n)
  nonempty : verts.Nonempty
  allowed : active ⊆ E
  inc : ∀ a ∈ active, a.val ⊆ verts
  bit : Bool
  extra : bit = true → ∃ a, verts = a.val ∧ active = {a}

variable {n : ℕ} {E : Finset (Pair n)}
theorem extw {x y : World n E} (v : x.verts = y.verts)
    (h : x.active = y.active) (b : x.bit = y.bit) : x = y := by
  cases x; cases y; congr
instance : Finite (World n E) :=
  Finite.of_injective (fun x : World n E => (x.verts, x.active, x.bit))
    (fun _ _ h => extw (congrArg Prod.fst h) (congrArg (fun z => z.2.1) h)
      (congrArg (fun z => z.2.2) h))
instance : Preorder (World n E) where
  le x y := y.verts ⊆ x.verts ∧ y.active ⊆ x.active
  le_refl _ := ⟨fun _ h => h, fun _ h => h⟩
  le_trans _ _ _ h k := ⟨k.1.trans h.1, k.2.trans h.2⟩

def live (a : Pair n) (ha : a ∈ E) (b : Bool) : World n E :=
  ⟨a.val, {a}, Finset.card_pos.mp (by rw [a.property]; decide),
    Finset.singleton_subset_iff.mpr ha, by simp, b, fun _ => ⟨a,rfl,rfl⟩⟩

/-- A mark is local: on the two active copies of an edge, the guard occurs
with both polarities. No point with an empty activation set beneath that edge
satisfies the guard. These points are just its passive pair and two endpoints. -/
def Mark (V : ℕ → World n E → Prop) (s q : Formula) (a : Pair n) (ha : a ∈ E) : Prop :=
  (∃ b, orderSat V (live a ha b) s ∧ orderSat V (live a ha b) q) ∧
  (∃ b, orderSat V (live a ha b) s ∧ ¬orderSat V (live a ha b) q) ∧
  ∀ t : World n E, t.verts ⊆ a.val → t.active = ∅ → ¬orderSat V t s

theorem cycle_iff_mark (V : ℕ → World n E → Prop) (s q : Formula) (z : World n E) :
    orderSat V z (cycleTest s q).dia ↔ ∃ a, ∃ ha : a ∈ z.active, Mark V s q a (z.allowed ha) := by
  classical
  constructor
  · intro hz
    obtain ⟨w, hzw, hw⟩ := (ord_dia ..).mp hz
    obtain ⟨hs, hb⟩ := (ord_conj ..).mp hw
    let S : Set (World n E) := {x | w ≤ x ∧ orderSat V x s}
    obtain ⟨x, hx⟩ := (Set.toFinite S).exists_maximal (show S.Nonempty from ⟨w,le_rfl,hs⟩)
    obtain ⟨hwx,hxs⟩ := hx.1
    have same {u : World n E} (hu : x ≤ u) (hsu : orderSat V u s) :
        u.verts = x.verts ∧ u.active = x.active := by
      have rev := hx.2 (show u ∈ S from ⟨hwx.trans hu,hsu⟩) hu
      exact ⟨Finset.Subset.antisymm hu.1 rev.1, Finset.Subset.antisymm hu.2 rev.2⟩
    obtain ⟨hp,hn⟩ := (ord_conj ..).mp (hb x hwx hxs)
    obtain ⟨p,hxp,hp⟩ := (ord_dia ..).mp hp
    obtain ⟨m,hxm,hm⟩ := (ord_dia ..).mp hn
    obtain ⟨hps,hpq⟩ := (ord_conj ..).mp hp
    obtain ⟨hms,hmq⟩ := (ord_conj ..).mp hm
    obtain ⟨pv,ph⟩ := same hxp hps
    obtain ⟨mv,mh⟩ := same hxm hms
    have dup : ∃ a, x.verts = a.val ∧ x.active = {a} := by
      by_contra nope
      have fb (t : World n E) (v : t.verts = x.verts) (h : t.active = x.active) : t.bit = false := by
        apply Bool.eq_false_iff.mpr
        intro ht
        obtain ⟨a,h1,h2⟩ := t.extra ht
        exact nope ⟨a,v.symm.trans h1,h.symm.trans h2⟩
      have eq : p = m := extw (pv.trans mv.symm) (ph.trans mh.symm) ((fb p pv ph).trans (fb m mv mh).symm)
      exact hmq (eq ▸ hpq)
    obtain ⟨a,xv,xh⟩ := dup
    have haz : a ∈ z.active := (hzw.trans hwx).2 (xh ▸ Finset.mem_singleton_self a)
    have ha := z.allowed haz
    have ep : p = live a ha p.bit := extw (pv.trans xv) (ph.trans xh) rfl
    have em : m = live a ha m.bit := extw (mv.trans xv) (mh.trans xh) rfl
    refine ⟨a,haz,⟨p.bit, ep ▸ hps, ep ▸ hpq⟩,⟨m.bit, em ▸ hms, em ▸ hmq⟩,?_⟩
    intro t ht h0 hts
    have hxt : x ≤ t := ⟨xv ▸ ht,h0 ▸ Finset.empty_subset _⟩
    have bad := (same hxt hts).2
    simp [h0,xh] at bad
  · rintro ⟨a,haz,⟨p,hps,hpq⟩,⟨m,hms,hmq⟩,h0⟩
    let ha := z.allowed haz
    have reach : z ≤ live a ha p := ⟨z.inc a haz, Finset.singleton_subset_iff.mpr haz⟩
    apply (ord_dia ..).mpr
    refine ⟨_,reach,(ord_conj ..).mpr ⟨hps,?_⟩⟩
    intro t ht hts
    have mem : a ∈ t.active := by
      by_contra h
      apply h0 t ht.1 _ hts
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro b hb
      have e : b = a := Finset.mem_singleton.mp (ht.2 hb)
      exact h (e ▸ hb)
    have back (b : Bool) : t ≤ live a ha b := ⟨t.inc a mem,Finset.singleton_subset_iff.mpr mem⟩
    exact (ord_conj ..).mpr ⟨(ord_dia ..).mpr ⟨_,back p,(ord_conj ..).mpr ⟨hps,hpq⟩⟩,
      (ord_dia ..).mpr ⟨_,back m,(ord_conj ..).mpr ⟨hms,hmq⟩⟩⟩

/-- The unique endpoint below a singleton. -/
def tip (i : Fin n) : World n E :=
  ⟨{i},∅,by simp,Finset.empty_subset _,by simp,false,by simp⟩

def passive (a : Pair n) : World n E :=
  ⟨a.val,∅,Finset.card_pos.mp (by rw [a.property]; decide),Finset.empty_subset _,by simp,false,by simp⟩

private theorem empty_bit {t : World n E} (h : t.active = ∅) : t.bit = false := by
  apply Bool.eq_false_iff.mpr
  intro ht
  obtain ⟨a,_,he⟩ := t.extra ht
  simp [h] at he

theorem tip_only {i : Fin n} {t : World n E} (ht : tip i ≤ t) : t = tip i := by
  have hv := t.nonempty.subset_singleton_iff.mp ht.1
  have ha : t.active = ∅ := Finset.subset_empty.mp ht.2
  exact extw hv ha (empty_bit ha)

theorem permanent_iff (V : ℕ → World n E → Prop) (A : Formula) (z : World n E) :
    orderSat V z A.box.dia ↔ ∃ i ∈ z.verts, orderSat V (tip i) A := by
  constructor
  · intro h
    obtain ⟨u,hu,hA⟩ := (ord_dia ..).mp h
    obtain ⟨i,hi⟩ := u.nonempty
    exact ⟨i,hu.1 hi,hA _ ⟨Finset.singleton_subset_iff.mpr hi,Finset.empty_subset _⟩⟩
  · rintro ⟨i,hi,hA⟩
    refine (ord_dia ..).mpr ⟨tip i,⟨Finset.singleton_subset_iff.mpr hi,Finset.empty_subset _⟩,?_⟩
    intro t ht
    exact tip_only ht ▸ hA

/-- Every world without an activated edge below the given pair is either
its passive pair or one of its two endpoints. -/
theorem passive_cases (a : Pair n) (t : World n E)
    (ht : t.verts ⊆ a.val) (h0 : t.active = ∅) :
    t = passive a ∨ ∃ i ∈ a.val, t = tip i := by
  by_cases hv : t.verts = a.val
  · exact Or.inl (extw hv h0 (empty_bit h0))
  · obtain ⟨i,hi⟩ := t.nonempty
    have hlt := Finset.card_lt_card (lt_of_le_of_ne ht hv)
    rw [a.property] at hlt
    have card : t.verts.card ≤ 1 := by omega
    have one : {i} = t.verts := Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr hi) (by simpa using card)
    exact Or.inr ⟨i,ht hi,extw one.symm h0 (empty_bit h0)⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def exactly (A : ι → Formula) (e : Finset ι) : Formula :=
  allOf Finset.univ fun i => if i ∈ e then (A i).box.dia else (A i).box.dia.neg

theorem exactly_iff (V : ℕ → World n E → Prop) (A : ι → Formula) (c : Fin n → ι)
    (partition : ∀ i j, orderSat V (tip i) (A j) ↔ c i = j) (e : Finset ι) (z : World n E) :
    orderSat V z (exactly A e) ↔ z.verts.image c = e := by
  classical
  have test (i : ι) : orderSat V z (A i).box.dia ↔ i ∈ z.verts.image c := by
    rw [permanent_iff, Finset.mem_image]
    simp_rw [partition]
  unfold exactly
  rw [ord_all]
  constructor
  · intro h
    ext i
    by_cases hi : i ∈ e
    · have pos := h i (Finset.mem_univ i)
      simp only [ite_eq_left hi] at pos
      exact iff_of_true ((test i).mp pos) hi
    · have neg := h i (Finset.mem_univ i)
      simp only [ite_eq_right hi] at neg
      exact iff_of_false (fun hval => neg ((test i).mpr hval)) hi
  · intro h i _
    by_cases hi : i ∈ e
    · simp only [ite_eq_left hi]
      exact (test i).mpr (h ▸ hi)
    · simp only [ite_eq_right hi]
      intro hval
      exact hi (h ▸ (test i).mp hval)

/-- The local criterion used in the edge-fiber substitution: an active
source edge has precisely the desired two endpoint colors, both guarded
polarities occur on its copies, and its passive pair fails the guard. -/
theorem colored_detector (V : ℕ → World n E → Prop) (A : ι → Formula) (c : Fin n → ι)
    (partition : ∀ i j, orderSat V (tip i) (A j) ↔ c i = j)
    (e : Finset ι) (two : e.card = 2) (s q : Formula) (z : World n E) :
    orderSat V z (cycleTest (conj s (exactly A e)) q).dia ↔
      ∃ a, ∃ h : a ∈ z.active, a.val.image c = e ∧
        (∃ b, orderSat V (live a (z.allowed h) b) s ∧ orderSat V (live a (z.allowed h) b) q) ∧
        (∃ b, orderSat V (live a (z.allowed h) b) s ∧ ¬orderSat V (live a (z.allowed h) b) q) ∧
        ¬orderSat V (passive a) s := by
  rw [cycle_iff_mark]
  have guard (x : World n E) :
      orderSat V x (conj s (exactly A e)) ↔ orderSat V x s ∧ x.verts.image c = e :=
    (ord_conj ..).trans (and_congr_right fun _ => exactly_iff V A c partition e x)
  constructor
  · rintro ⟨a,h,⟨p,hp,hpq⟩,⟨m,hm,hmq⟩,h0⟩
    obtain ⟨hps,col⟩ := (guard _).mp hp
    exact ⟨a,h,col,⟨p,hps,hpq⟩,⟨m,((guard _).mp hm).1,hmq⟩,
      fun hs => h0 (passive a) (Finset.Subset.refl _) rfl ((guard _).mpr ⟨hs,col⟩)⟩
  · rintro ⟨a,h,col,⟨p,hp,hpq⟩,⟨m,hm,hmq⟩,h0⟩
    refine ⟨a,h,⟨p,(guard _).mpr ⟨hp,col⟩,hpq⟩,⟨m,(guard _).mpr ⟨hm,col⟩,hmq⟩,?_⟩
    intro t hv he hg
    obtain ⟨hs,hc⟩ := (guard t).mp hg
    rcases passive_cases a t hv he with rfl | ⟨i,_,rfl⟩
    · exact h0 hs
    · have bad := congrArg Finset.card hc
      simp [tip,two] at bad

#print axioms colored_detector
#print axioms cycle_iff_mark
end McKinsey.EdgeComparison.Edge
