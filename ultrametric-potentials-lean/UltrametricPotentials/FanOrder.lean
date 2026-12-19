import FanVariation
import StraightDiagonals

/-!
# Ordered intersections with the spokes

The strict supporting sides imply positive orientation for every
increasing triple. The Euclidean chord ij therefore meets each
intermediate spoke 0k, in increasing order of the chord parameter.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Perturb
open Intrinsic Set
variable {p : ℕ → Plane} {n i j k : ℕ}

theorem PositivePolygon.faces (h : PositivePolygon p n) : SupportingFan p n 1 := by
  refine ⟨h.1,?_,?_,?_⟩
  · intro i hi le
    exact h.support 0 (by omega) 1 (by omega) (Or.inl rfl) i le (by omega) (by omega)
  · intro i hi lt
    exact h.support n le_rfl 0 (by omega) (Or.inr ⟨rfl,rfl⟩) i lt.le (by omega) (by omega)
  · intro i hi lt
    rw [one_mul,← rotate (p 0)]
    exact h.2 i lt.le (i+1) lt (Or.inl rfl) 0 (by omega) (by omega) (by omega)

theorem PositivePolygon.at_root (h : PositivePolygon p n) (hi : 0 < i) (ij : i < j) (jn : j ≤ n) :
    0 < area (p 0) (p i) (p j) := by
  have f := h.faces
  have step := f.increasing.lt hi ij jn
  have sign := (div_lt_div_iff₀ (f.positive i hi (ij.le.trans jn))
    (f.positive j (hi.trans ij) jn)).mp step
  rw [mul_comm (edgeHeight p 1 0 1 j)] at sign
  have eq := sub_pos.mpr sign
  rw [slope_minor,one_mul,one_mul] at eq
  have pos := f.first n h.1 le_rfl
  rw [one_mul] at pos
  exact pos_of_mul_pos_right eq pos.le

theorem PositivePolygon.triple (h : PositivePolygon p n) (ik : i < k) (kj : k < j) (jn : j ≤ n) :
    0 < area (p i) (p k) (p j) := by
  rcases (Nat.zero_le i).eq_or_lt with eq|hi
  · subst i; exact h.at_root ik kj jn
  induction j with
  | zero => omega
  | succ j ih =>
    have next : 0 < area (p i) (p j) (p (j+1)) := by
      rw [← rotate (p i)]
      exact h.2 j (by omega) (j+1) jn (Or.inl rfl) i (by omega) (by omega) (by omega)
    by_cases same : k = j
    · subst k; exact next
    have kj' : k < j := by omega
    have a := cycle_pos (h.at_root hi ik (by omega))
    have b := cycle_pos (h.at_root hi (ik.trans kj') (by omega))
    have c := cycle_pos (h.at_root hi (by omega : i < j+1) jn)
    have sign := add_pos (mul_pos (ih kj' (by omega)) c) (mul_pos next a)
    rw [← four_rays] at sign
    exact pos_of_mul_pos_left sign b.le

theorem PositivePolygon.spoke_meet (h : PositivePolygon p n)
    (hi : 0 < i) (ik : i < k) (kj : k < j) (jn : j ≤ n) :
    Meet (p i) (p j) (p 0) (p k) := by
  have m := quad_meet (h.at_root hi ik (by omega)) (h.at_root (hi.trans ik) kj jn)
    (h.at_root hi (ik.trans kj) jn) (h.triple ik kj jn)
  obtain ⟨s,hs,t,ht,eq⟩ := m
  exact ⟨t,ht,s,hs,eq.symm⟩

theorem crossing_order {a b o c d : Plane} {s t u v : ℝ}
    (ab : 0 < area o a b) (cd : 0 < area o c d) (hu : 0 < u) (hv : 0 < v)
    (left : point a b s = point o c u) (right : point a b t = point o d v) : s < t := by
  have line : area o (point a b s) (point a b t) = (t-s)*area o a b := by
    simp only [area,Tight.orient,point,lin]; ring
  have rays : area o (point o c u) (point o d v) = (u*v)*area o c d := by
    simp only [area,Tight.orient,point,lin]; ring
  rw [left,right,rays] at line
  have pos : 0 < (t-s)*area o a b := line ▸ mul_pos (mul_pos hu hv) cd
  exact sub_pos.mp (pos_of_mul_pos_left pos ab.le)

/-- Positive fan with exactly the boundary edges and all spokes. -/
def PositivePolygon.triangulation (h : PositivePolygon p n) : Triangulation p n where
  edge l r := l < r ∧ r ≤ n ∧ (l = 0 ∨ l+1 = r)
  root := ⟨by have := h.1; omega,le_rfl,Or.inl rfl⟩
  split := by
    intro l r e gap
    obtain ⟨_,le,alt⟩ := e
    have eq : l = 0 := by omega
    subst l
    refine ⟨r-1,by omega,by omega,⟨by omega,by omega,Or.inl rfl⟩,
      ⟨by omega,le,Or.inr (by omega)⟩,h.at_root (by omega) (by omega) le⟩

end UltrametricPotentials.Moments.Perturb
