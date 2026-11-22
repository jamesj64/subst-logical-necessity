module

public import McKinsey.Presentation
public import Mathlib.Logic.Encodable.Basic

/-! The Gödel–Tarski fragments of `L` and `Med` coincide. A passive frame on two
possible tokens per vertex covers the coordinate order. In the resulting truth
lemma only boxed atomic valuations are pulled back, so either active copy can
serve as a representative of its coordinate. -/

@[expose] public section
namespace McKinsey
namespace TokenCover

variable {α : Type*} [DecidableEq α]
abbrev Tokens (α : Type*) := Finset (α × Bool)

def Represents (S : Tokens α) (Y H : Finset α) : Prop :=
  (∀ i, i ∈ Y ↔ (i, false) ∈ S ∨ (i, true) ∈ S) ∧
  (∀ i, i ∈ H ↔ (i, false) ∈ S ∧ (i, true) ∈ S)

def vertices (S : Tokens α) := S.image Prod.fst
def active (S : Tokens α)  :=
  (vertices S).filter fun i => (i, false) ∈ S ∧ (i, true) ∈ S

theorem coords_rep (S : Tokens α) : Represents S (vertices S) (active S) := by
  have vertex (i : α) : i ∈ vertices S ↔ (i, false) ∈ S ∨ (i, true) ∈ S := by
    constructor
    · rintro hi
      obtain ⟨⟨j,b⟩, h, eq⟩ := Finset.mem_image.mp hi
      change j = i at eq
      subst j
      cases b <;> simp_all
    · rintro (h|h) <;> exact Finset.mem_image.mpr ⟨_, h, rfl⟩
  exact ⟨vertex, fun i => by simp [active, vertex]; tauto⟩

omit [DecidableEq α] in
theorem forth {S U : Tokens α} {Y H Z K : Finset α} (hs : Represents S Y H)
    (hu : Represents U Z K) (h : U ⊆ S) : Z ⊆ Y ∧ K ⊆ H := by
  constructor
  · intro i hi
    exact (hs.1 i).mpr (((hu.1 i).mp hi).imp (fun mem => h mem) (fun mem => h mem))
  · intro i hi
    obtain ⟨hf, ht⟩ := (hu.2 i).mp hi
    exact (hs.2 i).mpr ⟨h hf, h ht⟩

theorem back {S : Tokens α} {Y H Z K : Finset α} (hs : Represents S Y H)
    (hn : Z.Nonempty) (hk : K ⊆ Z) (hy : Z ⊆ Y) (hh : K ⊆ H) :
    ∃ U : Tokens α, U.Nonempty ∧ U ⊆ S ∧ Represents U Z K := by
  -- When both tokens are available at a deactivated vertex, retain the false one.
  let U := S.filter fun v => v.1 ∈ Z ∧ (v.1 ∈ K ∨ v.2 = false ∨ (v.1, false) ∉ S)
  have hf (i : α) : (i, false) ∈ U ↔ (i, false) ∈ S ∧ i ∈ Z := by simp [U]
  have hb (i : α) : (i, true) ∈ U ↔ (i, true) ∈ S ∧ i ∈ Z ∧ (i ∈ K ∨ (i, false) ∉ S) := by simp [U]
  have rep : Represents U Z K := by
    constructor
    · intro i
      rw [hf, hb]
      have supply : i ∈ Z → (i, false) ∈ S ∨ (i, true) ∈ S := fun hi => (hs.1 _).mp (hy hi)
      tauto
    · intro i
      rw [hf, hb]
      have supply : i ∈ K → (i, false) ∈ S ∧ (i, true) ∈ S := fun hi => (hs.2 _).mp (hh hi)
      have incl : i ∈ K → i ∈ Z := fun hi => hk hi
      tauto
  obtain ⟨i, hi⟩ := hn
  obtain h|h := (rep.1 i).mp hi <;> exact ⟨U, ⟨_, h⟩, Finset.filter_subset _ _, rep⟩

def bothTokens (Y H : Finset α) : Tokens α :=
  Y.image (fun i => (i, false)) ∪ H.image (fun i => (i, true))

theorem both_rep {Y H : Finset α} (incl : H ⊆ Y) : Represents (bothTokens Y H) Y H := by
  have h (i : α) : i ∈ H → i ∈ Y := fun hi => incl hi
  constructor <;> intro i <;> simp [bothTokens, Finset.mem_image] <;> tauto

end TokenCover
namespace Companion
open TokenCover

private abbrev Token := ℕ × Bool

private def coords (S : Tokens ℕ) (hn : S.Nonempty) : Point where
  Y := vertices S
  H := TokenCover.active S
  nonempty := hn.image _
  active_le := Finset.filter_subset _ _
  bit := false
  bit_ok := by simp

private abbrev Frame (X : Tokens ℕ) := FrameWorld X ∅
private def pulled {X : Tokens ℕ} (V : Model) (p : ℕ) (s : Frame X) : Prop :=
  Sat V (coords s.Y s.nonempty) (.box (.atom p))

private theorem truth {X : Tokens ℕ} (V : Model) (s : Frame X) (z : Point)
    (rep : Represents s.Y z.Y z.H) (A : Formula) :
    FrameWorld.satisfies (pulled V) s (A.subst fun p => .box (.atom p)) ↔
      Sat V z (A.subst fun p => .box (.atom p)) := by
  induction A generalizing s z with
  | atom p =>
    constructor
    · intro h
      exact fun t ht => h s ⟨fun _ hi => hi, fun _ hi => hi⟩ t
        (Sees.trans (x := coords s.Y s.nonempty) (y := z) (forth (coords_rep s.Y) rep (fun _ hi => hi)) ht)
    · intro h u hu t ht
      exact h t (Sees.trans (x := z) (y := coords u.Y u.nonempty) (forth rep (coords_rep u.Y) hu.1) ht)
  | bot => rfl
  | imp A B ihA ihB =>
    simp only [Formula.subst, FrameWorld.satisfies, Sat, ihA _ _ rep, ihB _ _ rep]
  | box A ih =>
    constructor
    · intro h t ht
      obtain ⟨U, hn, hUS, hu⟩ := back rep t.nonempty t.active_le ht.1 ht.2
      let u : Frame X := ⟨U, ∅, hn, hUS.trans s.vertices, fun _ hi => hi,
        Finset.empty_subset _, false, by simp⟩
      exact (ih u t hu).mp (h u ⟨hUS, Finset.empty_subset _⟩)
    · intro h u hu
      exact (ih u (coords u.Y u.nonempty) (coords_rep u.Y)).mpr
        (h _ (forth rep (coords_rep u.Y) hu.1))

/-- Even the full classical modal language with all atoms boxed has identical
validities on Medvedev frames and on the two-copy frames. -/
theorem boxed_atoms_iff (A : Formula) :
    (A.subst fun p => .box (.atom p)) ∈ L ↔ (A.subst fun p => .box (.atom p)) ∈ Med := by
  refine ⟨fun h => L_subset_Med h, ?_⟩
  intro h V z _
  have rep := both_rep z.active_le
  obtain ⟨i, hi⟩ := z.nonempty
  have hn : (bothTokens z.Y z.H).Nonempty := ((rep.1 i).mp hi).elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
  let s : Frame (bothTokens z.Y z.H) := ⟨bothTokens z.Y z.H, ∅, hn, fun _ h => h, fun _ h => h,
    Finset.empty_subset _, false, by simp⟩
  apply (truth V s z rep A).mp
  exact FrameWorld.valid_on_frame (Encodable.encode' Token) hn (Finset.empty_subset _)
    (Or.inr rfl) h (pulled V) s

/-- The language of intuitionistic propositional logic. -/
inductive IntFormula where
  | atom (p : ℕ)
  | bot
  | conj (A B : IntFormula)
  | disj (A B : IntFormula)
  | imp (A B : IntFormula)
  deriving DecidableEq, Repr

namespace IntFormula

/-- Box the implication at this stage. The translation then boxes each atom. -/
def modalConnectives : IntFormula → Formula
  | .atom p => .atom p
  | .bot => .bot
  | .conj A B => (modalConnectives A).conj (modalConnectives B)
  | .disj A B => (modalConnectives A).disj (modalConnectives B)
  | .imp A B => .box (.imp (modalConnectives A) (modalConnectives B))

def translate (A : IntFormula) : Formula :=
  (modalConnectives A).subst fun p => .box (.atom p)

def Forces (V : Model) (z : Point) : IntFormula → Prop
  | .atom p => V p z
  | .bot => False
  | .conj A B => Forces V z A ∧ Forces V z B
  | .disj A B => Forces V z A ∨ Forces V z B
  | .imp A B => ∀ t, Sees z t → Forces V t A → Forces V t B

def Persistent (V : Model) := ∀ p z t, Sees z t → V p z → V p t

/-- Intuitionistic validity on the passive (ordinary Medvedev) cones.
A persistent assignment on a cone extends globally by false off that cone. -/
def ML : Set IntFormula := {A | ∀ V, Persistent V → ∀ z, z.H = ∅ → Forces V z A}

private def interior (V : Model) : Model := fun p z => Sat V z (.box (.atom p))

private theorem interior_persistent (V : Model) : Persistent (interior V) :=
  fun _ _ _ h v t ht => v t (h.trans ht)

private theorem interior_eq {V : Model} (hv : Persistent V) : interior V = V := by
  funext p z
  exact propext ⟨fun h => h z (Sees.refl _), fun h t ht => hv p z t ht h⟩

private theorem translation_truth (V : Model) (z : Point) (A : IntFormula) :
    Sat V z A.translate ↔ Forces (interior V) z A := by
  induction A generalizing z with
  | atom | bot => rfl
  | conj A B ihA ihB =>
    change Sat V z (A.translate.conj B.translate) ↔ _
    exact (sat_conj ..).trans ((ihA z).and (ihB z))
  | disj A B ihA ihB =>
    change Sat V z (A.translate.disj B.translate) ↔ _
    exact (sat_disj ..).trans ((ihA z).or (ihB z))
  | imp A B ihA ihB =>
    change (∀ t, Sees z t → Sat V t A.translate → Sat V t B.translate) ↔ _
    simp only [ihA, ihB, Forces]

theorem translate_mem_Med_iff (A : IntFormula) : A.translate ∈ Med ↔ A ∈ ML := by
  constructor
  · intro h V hv z hz
    simpa only [interior_eq hv] using (translation_truth V z A).mp (h V z (Or.inr hz))
  · intro h V z hz
    exact (translation_truth V z A).mpr (h (interior V) (interior_persistent V) z
      (hz.resolve_left (by decide)))

/-- The Gödel–Tarski fragment of the two-copy fixed point is precisely ML. -/
theorem translate_mem_L_iff (A : IntFormula) : A.translate ∈ L ↔ A ∈ ML :=
  (boxed_atoms_iff A.modalConnectives).trans (translate_mem_Med_iff A)

end IntFormula
end Companion
end McKinsey
