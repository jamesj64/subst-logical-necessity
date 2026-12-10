module

public import McKinsey.Detector
public import McKinsey.FiniteSyntax

/-! A depth-two test for two oppositely labelled active copies. -/

@[expose] public section

namespace McKinsey
open Formula

/-- The guarded cells are s ∧ q and s ∧ ¬q. Reflexivity supplies each
guarded point's own cell, so this also expresses the alternating two-cycle. -/
def cycleTest (s q : Formula) : Formula :=
  conj s (box (imp s (conj (conj s q).dia (conj s q.neg).dia)))

def CycleMarked (V : Model) (s q : Formula) (i : ℕ) : Prop :=
  ¬ Sat V (endpoint i) s ∧
  ∀ b : Bool, ∃ c : Bool, Sat V (active i c) s ∧ (Sat V (active i c) q ↔ b = true)

theorem cycle_detect {V : Model} {s q : Formula} {z : Point}
    (h : Sat V z (cycleTest s q)) : ∃ i ∈ z.H, CycleMarked V s q i := by
  classical
  obtain ⟨hs, next⟩ := (sat_conj ..).mp h
  let rank (y : Point) := y.Y.card + y.H.card
  let P (n : ℕ) := ∃ y, Sees z y ∧ Sat V y s ∧ rank y = n
  have hex : ∃ n, P n := ⟨rank z, z, Sees.refl z, hs, rfl⟩
  obtain ⟨y, hzy, hsy, hmin⟩ := Nat.find_spec hex
  have same {t : Point} (hyt : Sees y t) (hst : Sat V t s) :
      t.Y = y.Y ∧ t.H = y.H := by
    have hle := Nat.find_min' hex (show P (rank t) from ⟨t, hzy.trans hyt, hst, rfl⟩)
    have hsum : y.Y.card + y.H.card ≤ t.Y.card + t.H.card := (le_of_eq hmin).trans hle
    have hY := Finset.card_le_card hyt.1
    have hH := Finset.card_le_card hyt.2
    exact ⟨Finset.eq_of_subset_of_card_le hyt.1 (by omega),
      Finset.eq_of_subset_of_card_le hyt.2 (by omega)⟩
  obtain ⟨pos, neg⟩ := (sat_conj ..).mp (next y hzy hsy)
  obtain ⟨t, hyt, hst, hqt⟩ := (by simpa only [sat_dia, sat_conj] using pos)
  obtain ⟨u, hyu, hsu, hqu⟩ := (by simpa only [sat_dia, sat_conj, sat_neg] using neg)
  obtain ⟨htY, htH⟩ := same hyt hst
  obtain ⟨huY, huH⟩ := same hyu hsu
  have dup : Dup y.Y y.H := by
    by_contra hd
    have ht : t.bit = false := Bool.eq_false_iff.mpr fun hb => hd (htY ▸ htH ▸ t.bit_ok hb)
    have hu : u.bit = false := Bool.eq_false_iff.mpr fun hb => hd (huY ▸ huH ▸ u.bit_ok hb)
    have he : t = u := point_ext (htY.trans huY.symm) (htH.trans huH.symm) (ht.trans hu.symm)
    exact hqu (he ▸ hqt)
  obtain ⟨i, hY, hH⟩ := dup
  have hi : i ∈ z.H := hzy.2 (hH ▸ Finset.mem_singleton_self i)
  have ht : t = active i t.bit := point_ext (htY.trans hY) (htH.trans hH) rfl
  have hu : u = active i u.bit := point_ext (huY.trans hY) (huH.trans hH) rfl
  refine ⟨i, hi, ?_, ?_⟩
  · intro he
    have hye : Sees y (endpoint i) :=
      ⟨Finset.singleton_subset_iff.mpr (hY ▸ Finset.mem_singleton_self i), Finset.empty_subset _⟩
    have eqH := (same hye he).2
    simp [endpoint, hH] at eqH
  · intro b
    cases b
    · exact ⟨u.bit, hu ▸ hsu, by simpa [← hu] using hqu⟩
    · exact ⟨t.bit, ht ▸ hst, by simpa [← ht] using hqt⟩

/-- Each guarded active copy at a marked vertex satisfies the detector. -/
theorem marked_cycle {V : Model} {s q : Formula} {i : ℕ} {b : Bool}
    (hm : CycleMarked V s q i) (hb : Sat V (active i b) s) :
    Sat V (active i b) (cycleTest s q) := by
  refine (sat_conj ..).mpr ⟨hb, fun t ht hs => ?_⟩
  obtain ⟨p, hp, hq⟩ := hm.2 true
  obtain ⟨n, hn, hnq⟩ := hm.2 false
  rcases active_cone ht with he | ha
  · exact (hm.1 (he ▸ hs)).elim
  · have reach (c : Bool) : Sees t (active i c) := ha ▸ active_sees_active i _ c
    exact (sat_conj ..).mpr ⟨(sat_dia ..).mpr ⟨_, reach p, (sat_conj ..).mpr ⟨hp, hq.mpr rfl⟩⟩,
      (sat_dia ..).mpr ⟨_, reach n, (sat_conj ..).mpr ⟨hn, fun h => Bool.noConfusion (hnq.mp h)⟩⟩⟩

theorem depth_cycleTest (s q : Formula) :
    (cycleTest s q).depth = max s.depth q.depth + 2 := by
  simp [cycleTest, depth]
  omega

end McKinsey
