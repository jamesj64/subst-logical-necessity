module

public import McKinsey.HyperedgeFrame
public import Mathlib.Data.Finset.Preimage

/-! The two renamed universes have disjoint positive vertex names. On every
nonempty set from either side the joint capacity is exactly its old capacity.
Thus amalgamation preserves the entire old cones, including all their copies. -/

@[expose] public section
namespace McKinsey.Hyperedge
noncomputable section
open Classical
variable {rank : ℕ}

private def name (b : Bool) : ℕ ↪ ℕ where
  toFun n := 2 * n + b.toNat + 1
  inj' := by intro i j h; dsimp at h; omega

private theorem names_ne {b c : Bool} {i j : ℕ} (h : name b i = name c j) : b = c := by
  cases b <;> cases c <;> simp [name] at h ⊢ <;> omega

private theorem equal_sides {b c : Bool} {I J : Finset ℕ} (hne : I.Nonempty)
    (eq : I.map (name b) = J.map (name c)) : b = c ∧ I = J := by
  obtain ⟨i, hi⟩ := hne
  have mem := Finset.mem_map_of_mem (name b) hi
  rw [eq] at mem
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp mem
  obtain rfl := names_ne hj.symm
  exact ⟨rfl, Finset.map_injective _ eq⟩

private def joinedCap (caps : Bool → Capacity) (Y : Finset ℕ) : ℕ :=
  if h : ∃ x : Bool × Finset ℕ, x.2.Nonempty ∧ x.2.map (name x.1) = Y then
    caps h.choose.1 h.choose.2 else 0

private theorem joinedCap_map (caps : Bool → Capacity) (b : Bool) {Y : Finset ℕ}
    (hne : Y.Nonempty) : joinedCap caps (Y.map (name b)) = caps b Y := by
  have h : ∃ x : Bool × Finset ℕ, x.2.Nonempty ∧ x.2.map (name x.1) = Y.map (name b) :=
    ⟨⟨b,Y⟩, hne, rfl⟩
  obtain ⟨eb, eY⟩ := equal_sides h.choose_spec.1 h.choose_spec.2
  simp only [joinedCap, dite_eq_left h, eb, eY]

private abbrev edgeNames (b : Bool) := (Finset.mapEmbedding (name b)).toEmbedding

private def rename (caps : Bool → Capacity) (b : Bool) (x : World rank (caps b)) :
    World rank (joinedCap caps) where
  Y := x.Y.map (name b)
  H := x.H.map (edgeNames b)
  nonempty := x.nonempty.map
  edges := by
    intro e he
    obtain ⟨h, hh, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨ne, card, sub⟩ := x.edges h hh
    exact ⟨ne.map, (Finset.card_map _).le.trans card, Finset.map_subset_map.mpr sub⟩
  copy := x.copy
  copy_lt := by rw [joinedCap_map _ _ x.nonempty]; exact x.copy_lt
  copy_ok hx := by simp [x.copy_ok hx, edgeNames]

private theorem rename_injective (caps : Bool → Capacity) (b : Bool) :
    Function.Injective (rename (rank := rank) caps b) := by
  intro x y h
  have hc := congrArg (fun z : World rank (joinedCap caps) => z.copy) h
  exact world_ext (Finset.map_injective _ (congrArg World.Y h))
    (Finset.map_injective _ (congrArg World.H h)) hc

private theorem rename_forth (caps : Bool → Capacity) (b : Bool)
    {x y : World rank (caps b)} (h : x ≤ y) : rename caps b x ≤ rename caps b y :=
  ⟨Finset.map_subset_map.mpr h.1, Finset.map_subset_map.mpr h.2⟩

private theorem rename_back (caps : Bool → Capacity) (b : Bool)
    {x : World rank (caps b)} {t : World rank (joinedCap caps)} (h : rename caps b x ≤ t) :
    ∃ y, x ≤ y ∧ rename caps b y = t := by
  obtain ⟨Y, subY, hY⟩ := Finset.subset_map_iff.mp h.1
  obtain ⟨H, subH, hH⟩ := Finset.subset_map_iff.mp h.2
  have ne : Y.Nonempty := Finset.map_nonempty.mp (hY ▸ t.nonempty)
  have edges (e) (he : e ∈ H) : e.Nonempty ∧ e.card ≤ rank ∧ e ⊆ Y := by
    have hem : edgeNames b e ∈ t.H := hH ▸ Finset.mem_map_of_mem _ he
    obtain ⟨hne, hc, _⟩ := x.edges e (subH he)
    exact ⟨hne, hc, Finset.map_subset_map.mp (hY ▸ (t.edges _ hem).2.2)⟩
  have dup (hb : t.copy ≠ 0) : H = {Y} := by
    apply Finset.map_injective (edgeNames b)
    rw [← hH, t.copy_ok hb, hY, Finset.map_singleton]
    rfl
  have small : t.copy < caps b Y + 2 := by
    have ht := t.copy_lt
    rw [hY, joinedCap_map _ _ ne] at ht
    exact ht
  exact ⟨⟨Y, H, ne, edges, t.copy, small, dup⟩, ⟨subY, subH⟩,
    world_ext hY.symm hH.symm rfl⟩

private theorem rename_truth (caps : Bool → Capacity) (b : Bool)
    (V : ℕ → World rank (caps b) → Prop) (W : ℕ → World rank (joinedCap caps) → Prop)
    (ha : ∀ p z, V p z ↔ W p (rename caps b z)) (A : Formula) (z : World rank (caps b)) :
    orderSat V z A ↔ orderSat W (rename caps b z) A := by
  simpa only [Formula.subst_id] using
    EdgeCluster.map_subst_truth V W (rename caps b) Formula.atom
    (fun {_ _} h => rename_forth caps b h) (fun {_ _} h => rename_back caps b h) ha A z

private def join {cap : Capacity} (x y : World rank cap) : World rank cap where
  Y := insert 0 (x.Y ∪ y.Y)
  H := x.H ∪ y.H
  nonempty := Finset.insert_nonempty _ _
  edges := by
    intro e he
    rcases Finset.mem_union.mp he with hl | hr
    · obtain ⟨hn, hc, sub⟩ := x.edges e hl
      exact ⟨hn, hc, fun i hi => Finset.mem_insert_of_mem (Finset.mem_union_left _ (sub hi))⟩
    · obtain ⟨hn, hc, sub⟩ := y.edges e hr
      exact ⟨hn, hc, fun i hi => Finset.mem_insert_of_mem (Finset.mem_union_right _ (sub hi))⟩
  copy := 0
  copy_lt := by omega
  copy_ok := by simp

private theorem join_left {cap : Capacity} (x y : World rank cap) : join x y ≤ x :=
  ⟨fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h), Finset.subset_union_left⟩

private theorem join_right {cap : Capacity} (x y : World rank cap) : join x y ≤ y :=
  ⟨fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_right _ h), Finset.subset_union_right⟩

private def jointModel (caps : Bool → Capacity) (M : ∀ b, ℕ → World rank (caps b) → Prop)
    (a : Assignment) : ℕ → World rank (joinedCap caps) → Prop :=
  fun p t => if 0 ∈ t.Y then a p else ∃ b z, rename caps b z = t ∧ M b p z

private theorem joint_side (caps : Bool → Capacity) (M : ∀ b, ℕ → World rank (caps b) → Prop)
    (a : Assignment) (b : Bool) (p : ℕ) (z : World rank (caps b)) :
    M b p z ↔ jointModel caps M a p (rename caps b z) := by
  have fresh : 0 ∉ (rename caps b z).Y := by simp [rename, name]
  rw [jointModel, ite_eq_right fresh]
  constructor
  · exact fun h => ⟨b, z, rfl, h⟩
  · rintro ⟨c, y, he, h⟩
    obtain rfl := (equal_sides y.nonempty (congrArg World.Y he)).1
    exact rename_injective _ _ he ▸ h

private theorem realize (a : Assignment) (bs : List Formula) :
    ∃ (cap : Capacity) (V : ℕ → World rank cap → Prop) (z : World rank cap),
      (∀ p, V p z ↔ a p) ∧
      ∀ B ∈ bs, B ∉ H rank → ∃ t, z ≤ t ∧ ¬orderSat V t B := by
  classical
  induction bs with
  | nil => exact ⟨fun _ => 0, fun p _ => a p, endpoint 0, fun _ => Iff.rfl, by simp⟩
  | cons B bs ih =>
    obtain ⟨cV, V, x, ha, fails⟩ := ih
    by_cases hB : B ∈ H rank
    · refine ⟨cV, V, x, ha, fun C hC hn => fails C ?_ hn⟩
      exact (List.mem_cons.mp hC).resolve_left (fun he => hn (he ▸ hB))
    · change ¬∀ (cap : Capacity) (W : ℕ → World rank cap → Prop) (y : World rank cap),
        orderSat W y B at hB
      push Not at hB
      obtain ⟨cW, W, y, hbad⟩ := hB
      let caps : Bool → Capacity := fun b => b.casesOn cV cW
      let M : ∀ b, ℕ → World rank (caps b) → Prop := fun b =>
        b.casesOn (motive := fun b => ℕ → World rank (caps b) → Prop) V W
      let U := jointModel caps M a
      let l := rename caps false x
      let r := rename caps true y
      refine ⟨joinedCap caps, U, join l r, fun _ => by simp [U, jointModel, join], ?_⟩
      intro C hC hn
      rcases List.mem_cons.mp hC with rfl | hC
      · exact ⟨r, join_right l r, fun h => hbad
          ((rename_truth caps true (M true) U (joint_side caps M a true) _ _).mpr h)⟩
      · obtain ⟨t, ht, hf⟩ := fails C hC hn
        exact ⟨_, (join_left l r).trans (rename_forth caps false ht), fun h => hf
          ((rename_truth caps false (M false) U (joint_side caps M a false) _ _).mpr h)⟩

private theorem support (A : Formula) : ∃ bs : List Formula, ∀ (a : Assignment) (cap : Capacity)
    (V : ℕ → World rank cap → Prop) z, (∀ p, V p z ↔ a p) →
    (∀ B ∈ bs, orderSat V z B.box ↔ B ∈ H rank) → (orderSat V z A ↔ eval (H rank) a A) := by
  induction A with
  | atom p => exact ⟨[], fun _ _ _ _ ha _ => ha p⟩
  | bot => exact ⟨[], fun _ _ _ _ _ _ => Iff.rfl⟩
  | box A => exact ⟨[A], fun _ _ _ _ _ h => h A (by simp)⟩
  | imp A B ihA ihB =>
    obtain ⟨l, hl⟩ := ihA
    obtain ⟨r, hr⟩ := ihB
    exact ⟨l ++ r, fun a cap V z ha h => imp_congr
      (hl a cap V z ha fun C hc => h C (List.mem_append_left _ hc))
      (hr a cap V z ha fun C hc => h C (List.mem_append_right _ hc))⟩

theorem valid_eval (a : Assignment) {A : Formula} (h : A ∈ H rank) : eval (H rank) a A := by
  obtain ⟨bs, agree⟩ := support (rank := rank) A
  obtain ⟨cap, V, z, ha, fails⟩ := realize (rank := rank) a bs
  apply (agree a cap V z ha ?_).mp (h cap V z)
  intro B hb
  constructor
  · intro hall
    by_contra hn
    obtain ⟨t, ht, hf⟩ := fails B hb hn
    exact hf (hall t ht)
  · exact fun hB t _ => hB _ V t

end
end McKinsey.Hyperedge
