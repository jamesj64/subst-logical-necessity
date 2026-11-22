module

public import McKinsey.FiniteOrder
public import McKinsey.FiniteSyntax
public import McKinsey.Presentation
public import Mathlib.Data.Fintype.Prod

/-! Finite frames with variable multiplicities at active singletons. The
stage bound counts copies; `extra u` counts copies after the first at `u`.
Every finite vertex set can be named by `Fin n`. -/

@[expose] public section

namespace McKinsey.ClusterSize
open Formula

structure World (n q : ℕ) (T : Finset (Fin n)) (extra : Fin n → Fin (q + 1)) where
  vertices : Finset (Fin n)
  active : Finset (Fin n)
  nonempty : vertices.Nonempty
  active_le : active ⊆ vertices
  allowed : active ⊆ T
  copy : Fin (q + 1)
  copy_ok : copy.val ≠ 0 → ∃ i, vertices = {i} ∧ active = {i} ∧ copy ≤ extra i

variable {n q : ℕ} {T : Finset (Fin n)} {extra : Fin n → Fin (q + 1)}

theorem world_ext {x y : World n q T extra} (hv : x.vertices = y.vertices)
    (ha : x.active = y.active) (hc : x.copy = y.copy) : x = y := by
  cases x; cases y; congr

instance : Finite (World n q T extra) :=
  Finite.of_injective (fun x : World n q T extra => (x.vertices, x.active, x.copy))
    (fun _ _ h => world_ext (congrArg Prod.fst h) (congrArg (fun t => t.2.1) h)
      (congrArg (fun t => t.2.2) h))

instance : Preorder (World n q T extra) where
  le x y := y.vertices ⊆ x.vertices ∧ y.active ⊆ x.active
  le_refl _ := ⟨fun _ h => h, fun _ h => h⟩
  le_trans _ _ _ h g := ⟨g.1.trans h.1, g.2.trans h.2⟩

/-- Validity on all finite frames with at most `k` copies at each active singleton. -/
def stage (k : ℕ) : Logic := {A | ∀ (n q : ℕ) (T : Finset (Fin n)) (extra : Fin n → Fin (q + 1)),
  (∀ i ∈ T, (extra i).val < k) → ∀ V (z : World n q T extra), orderSat V z A}

/-- Validity on finite frames with unrestricted finite multiplicities. -/
def omegaStage : Logic := {A | ∀ (n q : ℕ) (T : Finset (Fin n)) (extra : Fin n → Fin (q + 1)),
  ∀ V (z : World n q T extra), orderSat V z A}

theorem ord_all {α β : Type*} [LE α] (V : ℕ → α → Prop) (z : α) (s : Finset β)
    (f : β → Formula) : orderSat V z (allOf s f) ↔ ∀ i ∈ s, orderSat V z (f i) := by
  let v : Formula → Prop := orderSat V z
  have h := classical_determined (v := v) ⟨id, fun _ _ => Iff.rfl⟩
  change v _ ↔ ∀ i ∈ s, v _
  rw [h]
  exact eval_allOf ..

theorem ord_any {α β : Type*} [LE α] (V : ℕ → α → Prop) (z : α) (s : Finset β)
    (f : β → Formula) : orderSat V z (anyOf s f) ↔ ∃ i ∈ s, orderSat V z (f i) := by
  let v : Formula → Prop := orderSat V z
  have h := classical_determined (v := v) ⟨id, fun _ _ => Iff.rfl⟩
  change v _ ↔ ∃ i ∈ s, v _
  rw [h]
  exact eval_anyOf ..

theorem ord_conj {α : Type*} [LE α] (V : ℕ → α → Prop) (z : α) (A B : Formula) :
    orderSat V z (conj A B) ↔ orderSat V z A ∧ orderSat V z B := by
  classical
  simp [conj, neg, orderSat]

theorem ord_dia {α : Type*} [LE α] (V : ℕ → α → Prop) (z : α) (A : Formula) :
    orderSat V z (dia A) ↔ ∃ y, z ≤ y ∧ orderSat V y A := by
  classical
  simp [dia, neg, orderSat]

/-- The cells realize exactly one positive letter among the first `m`.
The unused Boolean rows make up the spare cell. -/
noncomputable def cell {m : ℕ} (j : Fin m) : Formula :=
  conj (atom j) (allOf (Finset.univ.erase j) fun i : Fin m => (atom i).neg)

noncomputable def markedRow (m : ℕ) : Formula := anyOf Finset.univ (@cell m)

noncomputable def detector (m : ℕ) : Formula :=
  conj (markedRow m) (box (imp (markedRow m) (allOf Finset.univ fun j : Fin m => (cell j).dia)))

theorem ord_cell {α : Type*} [LE α] {V : ℕ → α → Prop} {z : α} {m : ℕ} {j : Fin m} :
    orderSat V z (cell j) ↔ V j z ∧ ∀ i : Fin m, i ≠ j → ¬V i z := by
  simp only [cell, ord_conj, ord_all, Finset.mem_erase, Finset.mem_univ, and_true]
  rfl

theorem ord_marked {α : Type*} [LE α] {V : ℕ → α → Prop} {z : α} {m : ℕ} :
    orderSat V z (markedRow m) ↔ ∃ j : Fin m, orderSat V z (cell j) := by
  simp [markedRow, ord_any]

theorem detector_depth (m : ℕ) : (detector m).depth ≤ 2 := by
  have hc (j : Fin m) : (cell j).depth ≤ 0 := by
    simp only [cell, depth_conj, max_le_iff]
    exact ⟨Nat.le_refl _, depth_allOf_le fun _ _ => by simp [depth]⟩
  have hs : (markedRow m).depth ≤ 0 := depth_anyOf_le fun i _ => hc i
  have hd : (allOf Finset.univ fun j : Fin m => (cell j).dia).depth ≤ 1 :=
    depth_allOf_le fun j _ => by simp only [depth_dia]; exact Nat.succ_le_succ (hc j)
  simp only [detector, depth_conj, depth, max_le_iff]
  omega

/-- If the detector holds, some accessible cluster has at least `m` points.
The argument works on every finite preorder. -/
theorem detector_cluster {α : Type*} [Preorder α] [Finite α] (V : ℕ → α → Prop) (z : α)
    (m : ℕ) (h : orderSat V z (detector m)) :
    ∃ y, z ≤ y ∧ ∃ f : Fin m ↪ α, ∀ j, y ≤ f j ∧ f j ≤ y ∧ orderSat V (f j) (cell j) := by
  classical
  obtain ⟨hr, hb⟩ := (ord_conj ..).mp h
  let s : Set α := {y | z ≤ y ∧ orderSat V y (markedRow m)}
  obtain ⟨y, hy⟩ := (Set.toFinite s).exists_maximal (show s.Nonempty from ⟨z, le_rfl, hr⟩)
  obtain ⟨hzy, hry⟩ := hy.1
  have hrow := (ord_all ..).mp (hb y hzy hry)
  have ht (j : Fin m) := (ord_dia ..).mp (hrow j (Finset.mem_univ _))
  choose f hf using ht
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hij
    exact (ord_cell.mp (hf j).2).2 i hij (he ▸ (ord_cell.mp (hf i).2).1)
  refine ⟨y, hzy, ⟨f, hinj⟩, fun j => ⟨(hf j).1, ?_, (hf j).2⟩⟩
  exact hy.2 (show f j ∈ s from ⟨hzy.trans (hf j).1, ord_marked.mpr ⟨j, (hf j).2⟩⟩) (hf j).1

theorem copy_lt {k : ℕ} (hk : 0 < k) (h : ∀ i ∈ T, (extra i).val < k)
    (z : World n q T extra) : z.copy.val < k := by
  by_cases hz : z.copy.val = 0
  · simpa [hz] using hk
  · obtain ⟨i, _, ha, hi⟩ := z.copy_ok hz
    have him : i ∈ z.active := by simp [ha]
    exact lt_of_le_of_lt hi (h _ (z.allowed him))

/-- The next detector is impossible at every point of a size-bounded frame. -/
theorem neg_detector_mem_stage (k : ℕ) (hk : 0 < k) : (detector (k + 1)).neg ∈ stage k := by
  intro n q T extra hb V z hz
  obtain ⟨y, _, f, hf⟩ := detector_cluster V z (k + 1) hz
  let colors : Fin (k + 1) → Fin k := fun j => ⟨(f j).copy.val, copy_lt hk hb (f j)⟩
  have injective : Function.Injective colors := by
    intro i j he
    apply f.injective
    obtain ⟨hyi, hiy, _⟩ := hf i
    obtain ⟨hyj, hjy, _⟩ := hf j
    exact world_ext (Finset.Subset.antisymm (hyi.1.trans hjy.1) (hyj.1.trans hiy.1))
      (Finset.Subset.antisymm (hyi.2.trans hjy.2) (hyj.2.trans hiy.2)) (Fin.ext (congrArg (fun t : Fin k => t.val) he))
  have impossible : k + 1 ≤ k := by simpa using Fintype.card_le_of_injective colors injective
  exact (Nat.not_succ_le_self k) impossible

private abbrev Singleton (q : ℕ) := World 1 q Finset.univ (fun _ => Fin.last q)

private def copyAt {q : ℕ} (j : Fin (q + 1)) : Singleton q where
  vertices := {0}
  active := {0}
  nonempty := by simp
  active_le := fun _ h => h
  allowed := Finset.subset_univ _
  copy := j
  copy_ok := fun _ => ⟨0, rfl, rfl, Fin.le_last _⟩

/-- One active singleton with `k+1` copies refutes the next stage's separator. -/
theorem neg_detector_not_mem_succ (k : ℕ) : (detector (k + 1)).neg ∉ stage (k + 1) := by
  classical
  intro h
  let V (p : ℕ) (z : Singleton k) : Prop := z.vertices = {0} ∧ z.active = {0} ∧ z.copy.val = p
  have hc (j : Fin (k + 1)) : orderSat V (copyAt j) (cell j) := by
    apply ord_cell.mpr
    exact ⟨⟨rfl, rfl, rfl⟩, fun i hi h => hi (Fin.ext h.2.2.symm)⟩
  apply h 1 k Finset.univ (fun _ => Fin.last k) (fun _ _ => Nat.lt_succ_self k) V (copyAt 0)
  apply (ord_conj ..).mpr
  refine ⟨ord_marked.mpr ⟨0, hc 0⟩, ?_⟩
  intro y _ hy
  obtain ⟨i, hi⟩ := ord_marked.mp hy
  obtain ⟨hY, hH, _⟩ := (ord_cell.mp hi).1
  apply (ord_all ..).mpr
  intro j _
  apply (ord_dia ..).mpr
  refine ⟨copyAt j, ?_, hc j⟩
  exact ⟨hY ▸ (fun _ h => h), hH ▸ (fun _ h => h)⟩

theorem strict_stages (k : ℕ) (hk : 0 < k) : stage (k + 1) ⊂ stage k := by
  constructor
  · intro A h n q T extra hb
    exact h _ _ _ _ (fun i hi => Nat.lt_succ_of_lt (hb i hi))
  · intro h
    exact neg_detector_not_mem_succ k (h (neg_detector_mem_stage k hk))

theorem omega_eq_intersection : omegaStage = ⋂ k : ℕ, stage (k + 1) := by
  ext A
  simp only [Set.mem_iInter]
  constructor
  · intro h k n q T extra _
    exact h n q T extra
  · intro h n q T extra
    exact h q n q T extra (fun i _ => (extra i).isLt)

theorem omega_strict_stage (k : ℕ) (hk : 0 < k) : omegaStage ⊂ stage k := by
  constructor
  · intro A h n q T extra _
    exact h n q T extra
  · intro h
    have he : (detector (k + 1)).neg ∈ omegaStage := h (neg_detector_mem_stage k hk)
    exact neg_detector_not_mem_succ k (fun n q T extra _ => he n q T extra)

/-- A named version of the paper's two-copy frame projects onto any frame
on the same coordinates with one or two copies at its active singletons. -/
private abbrev DoubleFrame (T : Finset (Fin n)) := FrameWorld Finset.univ T

private def defaultCopy (x : DoubleFrame T) : World n q T extra :=
  ⟨x.Y, x.H, x.nonempty, x.active_le, x.active, 0, by simp⟩

private noncomputable def collapse (x : DoubleFrame T) : World n q T extra := by
  classical
  exact if h : x.bit = true ∧ ∃ w : World n q T extra,
      w.vertices = x.Y ∧ w.active = x.H ∧ w.copy.val = 1 then h.2.choose else defaultCopy x

private theorem collapse_coords (x : DoubleFrame T) :
    (collapse (extra := extra) x).vertices = x.Y ∧ (collapse (extra := extra) x).active = x.H := by
  classical
  unfold collapse
  split
  next h => exact ⟨h.2.choose_spec.1, h.2.choose_spec.2.1⟩
  next => exact ⟨rfl, rfl⟩

private theorem collapse_surjective (hb : ∀ i ∈ T, (extra i).val < 2) :
    Function.Surjective (collapse (extra := extra) (T := T)) := by
  classical
  intro w
  let x : DoubleFrame T := ⟨w.vertices, w.active, w.nonempty, Finset.subset_univ _, w.allowed,
    w.active_le, decide (w.copy.val ≠ 0), by
      intro h
      obtain ⟨i, hv, ha, _⟩ := w.copy_ok (of_decide_eq_true h)
      exact ⟨i, hv, ha⟩⟩
  refine ⟨x, world_ext (collapse_coords x).1 (collapse_coords x).2 (Fin.ext ?_)⟩
  by_cases hn : w.copy.val = 0
  · have hx : x.bit = false := by simp [x, hn]
    simp [collapse, hx, defaultCopy, hn]
  · have hw := copy_lt (by decide : 0 < 2) hb w
    have ho : w.copy.val = 1 := by omega
    have hx : x.bit = true := by simp [x, hn]
    have yes : x.bit = true ∧ ∃ t : World n q T extra,
        t.vertices = x.Y ∧ t.active = x.H ∧ t.copy.val = 1 := ⟨hx, w, rfl, rfl, ho⟩
    simpa only [collapse, dite_eq_left yes, ho] using yes.2.choose_spec.2.2

private theorem collapse_truth (hb : ∀ i ∈ T, (extra i).val < 2)
    (V : ℕ → World n q T extra → Prop) (x : DoubleFrame T) (A : Formula) :
    FrameWorld.satisfies (fun p t => V p (collapse t)) x A ↔ orderSat V (collapse x) A := by
  have sees (a b : DoubleFrame T) : FrameWorld.sees a b ↔
      collapse (extra := extra) a ≤ collapse b := by
    change _ ↔ (collapse (extra := extra) b).vertices ⊆ (collapse a).vertices ∧
      (collapse (extra := extra) b).active ⊆ (collapse a).active
    rw [(collapse_coords a).1, (collapse_coords b).1, (collapse_coords a).2, (collapse_coords b).2]
    rfl
  induction A generalizing x with
  | atom | bot => rfl
  | imp A B h g => exact imp_congr (h x) (g x)
  | box A h =>
    constructor
    · intro hall w hw
      obtain ⟨y, rfl⟩ := collapse_surjective hb w
      exact (h y).mp (hall _ ((sees ..).mpr hw))
    · intro hall y hy
      exact (h y).mpr (hall _ ((sees ..).mp hy))

private theorem L_subset_stage_two : L ⊆ stage 2 := by
  intro A h n q T extra hb V w
  obtain ⟨x, rfl⟩ := collapse_surjective hb w
  have hn : (Finset.univ : Finset (Fin n)).Nonempty := x.nonempty.mono x.vertices
  exact (collapse_truth hb V x A).mp (FrameWorld.valid_on_frame (FrameWorld.vertexNames _) hn
    (Finset.subset_univ T) (Or.inl rfl) h _ x)

private abbrev Standard (n : ℕ) (T : Finset (Fin n)) := World n 1 T (fun _ => Fin.last 1)

private def nameFrame {α : Type} [Fintype α] (e : α ≃ Fin n) {S : Finset α}
    (x : FrameWorld Finset.univ S) : Standard n (S.map e.toEmbedding) where
  vertices := x.Y.map e.toEmbedding
  active := x.H.map e.toEmbedding
  nonempty := x.nonempty.map
  active_le := Finset.map_subset_map.mpr x.active_le
  allowed := Finset.map_subset_map.mpr x.active
  copy := if x.bit then 1 else 0
  copy_ok := by
    cases hb : x.bit with
    | false => simp
    | true =>
      obtain ⟨i, hY, hH⟩ := x.bit_ok hb
      intro _
      exact ⟨e i, by simp [hY], by simp [hH], Fin.le_last _⟩

private def unnameFrame {α : Type} [Fintype α] (e : α ≃ Fin n) {S : Finset α}
    (w : Standard n (S.map e.toEmbedding)) : FrameWorld Finset.univ S where
  Y := w.vertices.map e.symm.toEmbedding
  H := w.active.map e.symm.toEmbedding
  nonempty := w.nonempty.map
  vertices := Finset.subset_univ _
  active := Finset.map_symm_subset.mpr w.allowed
  active_le := Finset.map_subset_map.mpr w.active_le
  bit := decide (w.copy.val = 1)
  bit_ok := by
    intro h
    have he := of_decide_eq_true h
    obtain ⟨i, hv, ha, _⟩ := w.copy_ok (by omega)
    exact ⟨e.symm i, by simp [hv], by simp [ha]⟩

private theorem unname_name {α : Type} [Fintype α] (e : α ≃ Fin n) {S : Finset α}
    (x : FrameWorld Finset.univ S) : unnameFrame e (nameFrame e x) = x := by
  apply FrameWorld.ext_coords
  · simp [unnameFrame, nameFrame, Finset.map_map]
  · simp [unnameFrame, nameFrame, Finset.map_map]
  · cases h : x.bit <;> simp [unnameFrame, nameFrame, h]

private theorem name_unname {α : Type} [Fintype α] (e : α ≃ Fin n) {S : Finset α}
    (w : Standard n (S.map e.toEmbedding)) : nameFrame e (unnameFrame e w) = w := by
  apply world_ext
  · simp [unnameFrame, nameFrame, Finset.map_map]
  · simp [unnameFrame, nameFrame, Finset.map_map]
  · apply Fin.ext
    by_cases h : w.copy.val = 1
    · simp [unnameFrame, nameFrame, h]
    · have hz : w.copy.val = 0 := by have := w.copy.isLt; omega
      simp [unnameFrame, nameFrame, hz]

private theorem name_truth {α : Type} [Fintype α] (e : α ≃ Fin n) {S : Finset α}
    (V : ℕ → FrameWorld Finset.univ S → Prop) (x : FrameWorld Finset.univ S) (A : Formula) :
    orderSat (fun p w => V p (unnameFrame e w)) (nameFrame e x) A ↔ FrameWorld.satisfies V x A := by
  have sees (x y : FrameWorld Finset.univ S) : nameFrame e x ≤ nameFrame e y ↔ FrameWorld.sees x y := by
    change (nameFrame e y).vertices ⊆ (nameFrame e x).vertices ∧
      (nameFrame e y).active ⊆ (nameFrame e x).active ↔ _
    simp only [nameFrame, Finset.map_subset_map, FrameWorld.sees]
  induction A generalizing x with
  | atom => simp [orderSat, FrameWorld.satisfies, unname_name]
  | bot => rfl
  | imp A B h g => exact imp_congr (h x) (g x)
  | box A h =>
    constructor
    · intro hall y hy
      exact (h y).mp (hall _ ((sees ..).mpr hy))
    · intro hall w hw
      obtain ⟨y, rfl⟩ : ∃ y, nameFrame e y = w := ⟨unnameFrame e w, name_unname e w⟩
      exact (h y).mpr (hall _ ((sees ..).mp hw))

/-- The second stage, allowing mixed one- and two-copy singletons, is exactly
the two-copy logic of the original construction. -/
theorem stage_two_eq_L : stage 2 = L := by
  apply Set.Subset.antisymm _ L_subset_stage_two
  intro A h
  apply (FrameWorld.theory_iff_finite_frames true A).mpr
  intro α _ _ S _ V x
  let e := Fintype.equivFin α
  exact (name_truth e V x A).mp (h _ 1 (S.map e.toEmbedding) (fun _ => Fin.last 1)
    (fun _ _ => by decide) _ _)

/-- Every stage includes the passive frames in its frame class. -/
theorem stage_subset_Med (k : ℕ) : stage k ⊆ Med := by
  intro A h
  apply (FrameWorld.theory_iff_finite_frames false A).mpr
  intro α _ _ S hs V x
  have hS : S = ∅ := hs.resolve_left (by decide)
  let e := Fintype.equivFin α
  exact (name_truth e V x A).mp (h _ 1 (S.map e.toEmbedding) (fun _ => Fin.last 1)
    (by simp [hS]) _ _)

end McKinsey.ClusterSize
