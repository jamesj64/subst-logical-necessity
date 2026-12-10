module

public import McKinsey.EdgeClusterFrame
public import Mathlib.Data.Finset.Preimage

/-! Amalgamation over disjoint vertex names, with an isolated vertex for the
prescribed atomic row. The embeddings preserve each old cone in its entirety. -/

@[expose] public section
namespace McKinsey.EdgeCluster

private abbrev edgeNames (f : ℕ ↪ ℕ) := (Finset.mapEmbedding f).toEmbedding

private def rename (f : ℕ ↪ ℕ) (x : World) : World where
  Y := x.Y.map f
  H := x.H.map (edgeNames f)
  nonempty := x.nonempty.map
  edges := by
    intro e he
    obtain ⟨h, hh, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨card, sub⟩ := x.edges h hh
    exact ⟨(Finset.card_map _).trans card, Finset.map_subset_map.mpr sub⟩
  bit := x.bit
  bit_ok hb := by simp [x.bit_ok hb, edgeNames]

private theorem rename_injective (f : ℕ ↪ ℕ) : Function.Injective (rename f) := by
  intro x y h
  have hb := congrArg World.bit h
  exact world_ext (Finset.map_injective f (congrArg World.Y h))
    (Finset.map_injective (edgeNames f) (congrArg World.H h)) hb

private theorem rename_forth (f : ℕ ↪ ℕ) {x y : World} (h : x ≤ y) : rename f x ≤ rename f y :=
  ⟨Finset.map_subset_map.mpr h.1, Finset.map_subset_map.mpr h.2⟩

private theorem rename_back (f : ℕ ↪ ℕ) {x t : World} (h : rename f x ≤ t) :
    ∃ y, x ≤ y ∧ rename f y = t := by
  obtain ⟨Y, subY, hY⟩ := Finset.subset_map_iff.mp h.1
  obtain ⟨H, subH, hH⟩ := Finset.subset_map_iff.mp h.2
  have ne : Y.Nonempty := Finset.map_nonempty.mp (hY ▸ t.nonempty)
  have edges (e) (he : e ∈ H) : e.card = 2 ∧ e ⊆ Y := by
    have hem : edgeNames f e ∈ t.H := hH ▸ Finset.mem_map_of_mem _ he
    exact ⟨(x.edges e (subH he)).1, Finset.map_subset_map.mp (hY ▸ (t.edges _ hem).2)⟩
  have dup (hb : t.bit = true) : H = {Y} := by
    apply Finset.map_injective (edgeNames f)
    rw [← hH, t.bit_ok hb, hY, Finset.map_singleton]
    rfl
  exact ⟨⟨Y, H, ne, edges, t.bit, dup⟩, ⟨subY, subH⟩, world_ext hY.symm hH.symm rfl⟩

private theorem rename_truth (f : ℕ ↪ ℕ) (V W : Model)
    (ha : ∀ p z, V p z ↔ W p (rename f z)) (A : Formula) (z : World) :
    orderSat V z A ↔ orderSat W (rename f z) A := by
  simpa only [Formula.subst_id] using map_subst_truth V W (rename f) Formula.atom
    (fun {_ _} h => rename_forth f h) (fun {_ _} h => rename_back f h) ha A z

/-- Odd and positive even names leave zero free for the isolated vertex. -/
private def name (b : Bool) : ℕ ↪ ℕ where
  toFun n := 2 * n + b.toNat + 1
  inj' := by intro i j h; dsimp at h; omega

private theorem names_ne {b c : Bool} {i j : ℕ} (h : name b i = name c j) : b = c := by
  cases b <;> cases c <;> simp [name] at h ⊢ <;> omega

private theorem side_eq {b c : Bool} {x y : World} (h : rename (name b) x = rename (name c) y) :
    b = c := by
  obtain ⟨i, hi⟩ := x.nonempty
  have hm : name b i ∈ (rename (name b) x).Y := Finset.mem_map_of_mem _ hi
  rw [h] at hm
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hm
  exact names_ne hj.symm

private def join (x y : World) : World where
  Y := insert 0 (x.Y ∪ y.Y)
  H := x.H ∪ y.H
  nonempty := Finset.insert_nonempty _ _
  edges := by
    intro e he
    rcases Finset.mem_union.mp he with hl | hr
    · obtain ⟨c, sub⟩ := x.edges e hl
      exact ⟨c, fun i hi => Finset.mem_insert_of_mem (Finset.mem_union_left _ (sub hi))⟩
    · obtain ⟨c, sub⟩ := y.edges e hr
      exact ⟨c, fun i hi => Finset.mem_insert_of_mem (Finset.mem_union_right _ (sub hi))⟩
  bit := false
  bit_ok := by simp

private theorem join_left (x y : World) : join x y ≤ x :=
  ⟨fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h), Finset.subset_union_left⟩

private theorem join_right (x y : World) : join x y ≤ y :=
  ⟨fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_right _ h), Finset.subset_union_right⟩

private def jointModel (M : Bool → Model) (a : Assignment) : Model :=
  fun p t => if 0 ∈ t.Y then a p else ∃ b z, rename (name b) z = t ∧ M b p z

private theorem joint_side (M : Bool → Model) (a : Assignment) (b : Bool) (p : ℕ) (z : World) :
    M b p z ↔ jointModel M a p (rename (name b) z) := by
  have fresh : 0 ∉ (rename (name b) z).Y := by simp [rename, name]
  rw [jointModel, ite_eq_right fresh]
  constructor
  · exact fun h => ⟨b, z, rfl, h⟩
  · rintro ⟨c, y, he, h⟩
    obtain rfl := side_eq he
    exact rename_injective _ he ▸ h

private theorem realize (a : Assignment) (bs : List Formula) :
    ∃ (V : Model) (z : World), (∀ p, V p z ↔ a p) ∧
      ∀ B ∈ bs, B ∉ K → ∃ t, z ≤ t ∧ ¬orderSat V t B := by
  classical
  induction bs with
  | nil => exact ⟨fun p _ => a p, endpoint 0, fun _ => Iff.rfl, by simp⟩
  | cons B bs ih =>
    obtain ⟨V, x, ha, fails⟩ := ih
    by_cases hB : B ∈ K
    · refine ⟨V, x, ha, fun C hC hn => fails C ?_ hn⟩
      exact (List.mem_cons.mp hC).resolve_left (fun he => hn (he ▸ hB))
    · change ¬∀ (W : Model) (y : World), orderSat W y B at hB
      push Not at hB
      obtain ⟨W, y, hbad⟩ := hB
      let M : Bool → Model := fun b => if b then W else V
      let U := jointModel M a
      let l := rename (name false) x
      let r := rename (name true) y
      refine ⟨U, join l r, fun _ => by simp [U, jointModel, join], ?_⟩
      intro C hC hn
      rcases List.mem_cons.mp hC with rfl | hC
      · exact ⟨r, join_right l r, fun h => hbad
          ((rename_truth _ (M true) U (joint_side M a true) _ _).mpr h)⟩
      · obtain ⟨t, ht, hf⟩ := fails C hC hn
        exact ⟨_, (join_left l r).trans (rename_forth _ ht), fun h => hf
          ((rename_truth _ (M false) U (joint_side M a false) _ _).mpr h)⟩

/-- The atomic row and the outermost boxes suffice to evaluate a formula. -/
private theorem support (A : Formula) : ∃ bs : List Formula, ∀ (a : Assignment) (V : Model) z,
    (∀ p, V p z ↔ a p) → (∀ B ∈ bs, orderSat V z B.box ↔ B ∈ K) →
    (orderSat V z A ↔ eval K a A) := by
  induction A with
  | atom p => exact ⟨[], fun _ _ _ ha _ => ha p⟩
  | bot => exact ⟨[], fun _ _ _ _ _ => Iff.rfl⟩
  | box A => exact ⟨[A], fun _ _ _ _ h => h A (by simp)⟩
  | imp A B ihA ihB =>
    obtain ⟨l, hl⟩ := ihA
    obtain ⟨r, hr⟩ := ihB
    exact ⟨l ++ r, fun a V z ha h => imp_congr
      (hl a V z ha fun C hc => h C (List.mem_append_left _ hc))
      (hr a V z ha fun C hc => h C (List.mem_append_right _ hc))⟩

theorem valid_eval (a : Assignment) {A : Formula} (h : A ∈ K) : eval K a A := by
  obtain ⟨bs, agree⟩ := support A
  obtain ⟨V, z, ha, fails⟩ := realize a bs
  apply (agree a V z ha ?_).mp (h V z)
  intro B hb
  constructor
  · intro hall
    by_contra hn
    obtain ⟨t, ht, hf⟩ := fails B hb hn
    exact hf (hall t ht)
  · exact fun hB t _ => hB V t

end McKinsey.EdgeCluster
