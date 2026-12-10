import McKinsey.FiniteIntersections

/-! Exploratory: the coordinate part of the hyperedge encoding. The detector semantics
and the full McKinsey theorem in the accompanying note are not assumed or asserted here. -/
namespace HyperedgeArity
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

structure Coord (α : Type*) [DecidableEq α] where
  Y : Finset α
  H : Finset (Finset α)
  ne : Y.Nonempty
  supported : ∀ h ∈ H, h ⊆ Y

theorem coord_ext {u v : Coord α} (hY : u.Y = v.Y) (hH : u.H = v.H) : u = v := by
  cases u; cases v; congr

def Shrinks (u v : Coord α) : Prop := v.Y ⊆ u.Y ∧ v.H ⊆ u.H

variable (c : α → β) (good : Finset α → Prop)

noncomputable def project (z : Coord α) : Coord β := by
  classical
  exact {
    Y := z.Y.image c
    H := (z.H.filter good).image (Finset.image c)
    ne := z.ne.image _
    supported := by
      intro e he
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp he
      exact Finset.image_subset_image (z.supported h (Finset.mem_filter.mp hh).1)
  }

@[simp] theorem project_Y (z : Coord α) : (project c good z).Y = z.Y.image c := rfl

theorem mem_project_H (z : Coord α) (e : Finset β) :
    e ∈ (project c good z).H ↔ ∃ h ∈ z.H, good h ∧ h.image c = e := by
  classical
  change _ ∈ Finset.image _ (z.H.filter good) ↔ _
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨h, ⟨hh, hg⟩, hc⟩; exact ⟨h, hh, hg, hc⟩
  · rintro ⟨h, hh, hg, hc⟩; exact ⟨h, ⟨hh, hg⟩, hc⟩

theorem forth {z t : Coord α} (ht : Shrinks z t) :
    Shrinks (project c good z) (project c good t) := by
  refine ⟨Finset.image_subset_image ht.1, ?_⟩
  intro e he
  obtain ⟨h, hh, hg, rfl⟩ := (mem_project_H c good t e).mp he
  exact (mem_project_H c good z _).mpr ⟨h, ht.2 hh, hg, rfl⟩

theorem back {z : Coord α} {t : Coord β} (ht : Shrinks (project c good z) t) :
    ∃ y : Coord α, Shrinks z y ∧ project c good y = t := by
  classical
  let Y := z.Y.filter (fun u => c u ∈ t.Y)
  let H := z.H.filter (fun h => good h ∧ h.image c ∈ t.H)
  have imageY : Y.image c = t.Y := by
    ext i
    constructor
    · intro hi
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
      exact (Finset.mem_filter.mp hu).2
    · intro hi
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (ht.1 hi)
      exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hi⟩, rfl⟩
  have hne : Y.Nonempty := by
    obtain ⟨i, hi⟩ := t.ne
    obtain ⟨u, hu, _⟩ := Finset.mem_image.mp (imageY ▸ hi : i ∈ Y.image c)
    exact ⟨u, hu⟩
  let y : Coord α := ⟨Y, H, hne, by
    intro h hh u hu
    obtain ⟨hz, _, hit⟩ := Finset.mem_filter.mp hh
    exact Finset.mem_filter.mpr ⟨z.supported h hz hu, t.supported _ hit (Finset.mem_image_of_mem c hu)⟩⟩
  refine ⟨y, ⟨Finset.filter_subset _ _, Finset.filter_subset _ _⟩, ?_⟩
  have imageH : (project c good y).H = t.H := by
    ext e
    rw [mem_project_H]
    constructor
    · rintro ⟨h, hh, _, rfl⟩; exact (Finset.mem_filter.mp hh).2.2
    · intro he
      obtain ⟨h, hh, hg, rfl⟩ := (mem_project_H c good z _).mp (ht.2 he)
      exact ⟨h, Finset.mem_filter.mpr ⟨hh,hg,he⟩, hg, rfl⟩
  exact coord_ext imageY imageH

def elementary (h : Finset α) (hh : h.Nonempty) : Coord α :=
  ⟨h, {h}, hh, by intro e he; obtain rfl := Finset.mem_singleton.mp he; exact Finset.Subset.rfl⟩

/-- The back lift at a duplicated coordinate can be chosen elementary; hence its
available copies, not the arbitrary ordinary coordinate from back, can supply all labels. -/
theorem elementary_back {z : Coord α} {e : Finset β} (he : e.Nonempty)
    (ht : Shrinks (project c good z) (elementary e he)) :
    ∃ (h : Finset α) (hne : h.Nonempty), good h ∧ Shrinks z (elementary h hne) ∧
      project c good (elementary h hne) = elementary e he := by
  classical
  have hem : e ∈ (project c good z).H := ht.2 (Finset.mem_singleton_self e)
  obtain ⟨h, hh, hg, rfl⟩ := (mem_project_H c good z e).mp hem
  obtain ⟨i, hi⟩ := he
  obtain ⟨u, hu, _⟩ := Finset.mem_image.mp hi
  let hne : h.Nonempty := ⟨u,hu⟩
  refine ⟨h,hne,hg,⟨z.supported h hh, Finset.singleton_subset_iff.mpr hh⟩, ?_⟩
  apply coord_ext
  · rfl
  ext k
  rw [mem_project_H]
  simp [elementary, hg, eq_comm]

/-- Finite-preorder semantics of the guarded multi-label recurrence. -/
def recurrence {W I : Type*} [Preorder W] (guard : W → Prop) (label : W → I) (x : W) : Prop :=
  guard x ∧ ∀ y, x ≤ y → guard y → ∀ j, ∃ t, y ≤ t ∧ guard t ∧ label t = j

/-- General guarded-cycle detection with a hereditary certificate. This is the
semantic heart of the equivalence defining Q_e; the certificate's construction
from endpoint colors is supplied in the mathematical note. -/
theorem guarded_detection {W I : Type*} [Preorder W] [Finite W]
    (guard cert : W → Prop) (label : W → I)
    (hered : ∀ {x y : W}, x ≤ y → cert x → cert y) (z : W) :
    (∃ x, z ≤ x ∧ recurrence guard label x ∧ cert x) ↔
      ∃ y, z ≤ y ∧ cert y ∧ guard y ∧
        (∀ t, y ≤ t → guard t → t ≤ y) ∧
        ∀ j, ∃ t, y ≤ t ∧ t ≤ y ∧ guard t ∧ label t = j := by
  constructor
  · rintro ⟨x, hzx, ⟨gx, push⟩, cx⟩
    let S : Set W := {y | x ≤ y ∧ guard y}
    obtain ⟨y, hy⟩ := (Set.toFinite S).exists_maximal (show S.Nonempty from ⟨x, le_rfl, gx⟩)
    obtain ⟨hxy, gy⟩ := hy.1
    have ret (t : W) (hyt : y ≤ t) (gt : guard t) : t ≤ y :=
      hy.2 (show t ∈ S from ⟨hxy.trans hyt, gt⟩) hyt
    refine ⟨y, hzx.trans hxy, hered hxy cx, gy, ret, ?_⟩
    intro j
    obtain ⟨t, hyt, gt, lt⟩ := push y hxy gy j
    exact ⟨t, hyt, ret t hyt gt, gt, lt⟩
  · rintro ⟨y, hzy, cy, gy, ret, labels⟩
    refine ⟨y, hzy, ⟨gy, ?_⟩, cy⟩
    intro t hyt gt j
    obtain ⟨v, hyv, _, gv, lv⟩ := labels j
    exact ⟨v, (ret t hyt gt).trans hyv, gv, lv⟩

end HyperedgeArity

#print axioms HyperedgeArity.forth
#print axioms HyperedgeArity.back
#print axioms HyperedgeArity.elementary_back

#print axioms HyperedgeArity.guarded_detection
