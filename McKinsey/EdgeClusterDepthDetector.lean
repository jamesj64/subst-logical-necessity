module

public import McKinsey.EdgeClusterDetector

/-! Depth-three detection of a represented edge. Mark selected worlds as
color certificates: a certificate that names color i must force its whole
cone into ordinary propositional cell i. Thus a guarded point seeing such
a certificate sees an endpoint of color i, without nesting the endpoint-color
test inside the alternating cycle. -/

@[expose] public section
namespace McKinsey.EdgeCluster.DepthThree
open Formula
open ClusterSize (ord_conj ord_dia ord_all)
noncomputable section
open Classical

def markerIndex (r : World) := guardIndex r + 1

def mark (r : World) (i : ℕ) :=
  conj (atom (markerIndex r)) (colorCell r.Y r.nonempty.choose i)

/-- Certify all promised colors throughout this cone; require every guarded
world to reach a certificate for each of the two target colors. -/
def certificate (r : World) (e : Finset ℕ) : Formula :=
  conj (box (allOf e fun i => imp (mark r i) (colorCell r.Y r.nonempty.choose i).box))
    (box (imp (atom (guardIndex r)) (allOf e fun i => (mark r i).dia)))

def edgeTest (r : World) (e : Finset ℕ) : Formula :=
  (conj (cycleTest (atom (guardIndex r)) (atom 0)) (certificate r e)).dia

def Represents (r : World) (V : Model) (h e : Finset ℕ) : Prop :=
  ∃ x : World, x.Y = h ∧ x.H = {h} ∧
    GuardedCluster V (atom (guardIndex r)) (atom 0) x ∧ orderSat V x (certificate r e)

private theorem certificate_mono {r : World} {e : Finset ℕ} {V : Model} {x y : World}
    (hxy : x ≤ y) (hx : orderSat V x (certificate r e)) : orderSat V y (certificate r e) := by
  obtain ⟨h₁, h₂⟩ := (ord_conj ..).mp hx
  exact (ord_conj ..).mpr ⟨fun w hw => h₁ w (hxy.trans hw), fun w hw => h₂ w (hxy.trans hw)⟩

theorem represented_colors {r : World} {V : Model} {h e : Finset ℕ}
    (he : e ∈ r.H) (rep : Represents r V h e) : h.image (color r V) = e := by
  obtain ⟨x, rfl, hh, cluster, cert⟩ := rep
  have eh : x.Y ∈ x.H := hh ▸ Finset.mem_singleton_self x.Y
  obtain ⟨y, hxy, _, hg, _⟩ := cluster.both true
  obtain ⟨reliable, reach⟩ := (ord_conj ..).mp cert
  have sub : e ⊆ x.Y.image (color r V) := by
    intro i hi
    obtain ⟨t, hyt, hmark⟩ := (ord_dia ..).mp ((ord_all ..).mp (reach y hxy hg) i hi)
    obtain ⟨u, hu⟩ := t.nonempty
    have hb := (ord_all ..).mp (reliable t (hxy.trans hyt)) i hi hmark (endpoint u) (le_endpoint hu)
    let v := orderSat V (endpoint u)
    have hv : IsClassical v := ⟨id, fun _ _ => Iff.rfl⟩
    have eq : color r V u = i :=
      ((congrFun (classical_determined hv) _).to_iff.trans (eval_colorCell ..)).mp hb
    exact Finset.mem_image.mpr ⟨u, (hxy.trans hyt).1 hu, eq⟩
  have left := Finset.card_image_le (f := color r V) (s := x.Y)
  have right := (r.edges _ he).1
  have size := (x.edges _ eh).1
  exact (Finset.eq_of_subset_of_card_le sub (by omega)).symm

theorem represented_bits {r : World} {V : Model} {h e : Finset ℕ}
    (rep : Represents r V h e) (b : Bool) :
    ∃ t : World, t.Y = h ∧ t.H = {h} ∧ (V 0 t ↔ b = true) := by
  obtain ⟨x, hy, hh, hm, _⟩ := rep
  obtain ⟨t, hxt, htx, _, hb⟩ := hm.both b
  obtain ⟨ey, eh⟩ := coords_of_mutual htx hxt
  exact ⟨t, ey.trans hy, eh.trans hh, hb⟩

theorem sat_edgeTest (r : World) (V : Model) (z : World) (e : Finset ℕ) (_he : e ∈ r.H) :
    orderSat V z (edgeTest r e) ↔ ∃ h ∈ z.H, Represents r V h e := by
  have finite (w : World) : (Set.Ici w).Finite := @Set.toFinite _ _ (inferInstance : Finite (Frame w))
  constructor
  · intro h
    obtain ⟨w, hzw, hw⟩ := (ord_dia ..).mp h
    obtain ⟨cycle, cert⟩ := (ord_conj ..).mp hw
    obtain ⟨x, hwx, hm⟩ := (possible_cycle_iff V w _ _ (finite w)).mp
      ((ord_dia ..).mpr ⟨w, le_rfl, cycle⟩)
    have dup := guarded_dup hm
    exact ⟨x.Y, (hzw.trans hwx).2 (dup ▸ Finset.mem_singleton_self _), x, rfl, dup, hm,
      certificate_mono hwx cert⟩
  · rintro ⟨h, hh, x, rfl, hx, hm, cert⟩
    have hzx : z ≤ x := ⟨(z.edges _ hh).2, hx ▸ Finset.singleton_subset_iff.mpr hh⟩
    obtain ⟨w, hxw, cy⟩ := (ord_dia ..).mp
      ((possible_cycle_iff V x _ _ (finite x)).mpr ⟨x, le_rfl, hm⟩)
    exact (ord_dia ..).mpr ⟨w, hzx.trans hxw, (ord_conj ..).mpr ⟨cy, certificate_mono hxw cert⟩⟩

theorem edgeTest_depth_le (r : World) (e : Finset ℕ) : (edgeTest r e).depth ≤ 3 := by
  have zero (i : ℕ) : (mark r i).depth = 0 := by simp [mark, depth]
  have ok₁ : (allOf e fun i => imp (mark r i) (colorCell r.Y r.nonempty.choose i).box).depth ≤ 1 :=
    depth_allOf_le fun i _ => by simp [depth, zero]
  have ok₂ : (allOf e fun i => (mark r i).dia).depth ≤ 1 :=
    depth_allOf_le fun i _ => by simp [zero]
  simp only [edgeTest, depth_dia, depth_conj, depth_cycleTest, depth, certificate]
  omega

end
end McKinsey.EdgeCluster.DepthThree
