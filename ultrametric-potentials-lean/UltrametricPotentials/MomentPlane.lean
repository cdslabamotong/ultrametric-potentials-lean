import IntrinsicPlane
import TriangleGeometry

/-!
# Signed double areas for the moment argument

All positions are developed coordinates. No injectivity is required.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments
open Intrinsic Set

abbrev area := Tight.orient

def point (a b : Plane) (t : ℝ) : Plane := lin (1-t) t a b

theorem rotate (a b c : Plane) : area b c a = area a b c :=
  Tight.orient_rotate a b c

theorem flip (a b c : Plane) : area b a c = -area a b c := by
  unfold area Tight.orient; ring

theorem flipRight (a b c : Plane) : area a c b = -area a b c := by
  unfold area Tight.orient; ring

@[simp] theorem repeatLeft (a b : Plane) : area a b a = 0 := by
  unfold area Tight.orient; ring

@[simp] theorem repeatRight (a b : Plane) : area a b b = 0 := by
  unfold area Tight.orient; ring

@[simp] theorem repeatPair (a b : Plane) : area a a b = 0 := by
  unfold area Tight.orient; ring

theorem along (a b c d : Plane) (s : ℝ) :
    area a b (point c d s) = (1-s)*area a b c+s*area a b d := by
  simp only [area,Tight.orient,point,lin]; ring

@[simp] theorem collinear (a b : Plane) (t : ℝ) : area a b (point a b t) = 0 := by
  rw [along,repeatLeft,repeatRight]; ring

theorem blend {l r u : ℝ} (h : u ∈ Icc (0:ℝ) 1) (hl : 0 ≤ l) (hr : 0 ≤ r) :
    0 ≤ (1-u)*l + u*r :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr h.2) hl) (mul_nonneg h.1 hr)

theorem blend' {l r u : ℝ} (h : u ∈ Icc (0:ℝ) 1) (hl : l ≤ 0) (hr : r ≤ 0) :
    (1-u)*l + u*r ≤ 0 :=
  add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.2) hl)
    (mul_nonpos_of_nonneg_of_nonpos h.1 hr)

def Meet (i j l r : Plane) : Prop :=
  ∃ t ∈ Ioo (0:ℝ) 1, ∃ u ∈ Ioo (0:ℝ) 1, point i j t = point l r u

variable {i j l r : Plane}

theorem Meet.line (h : Meet i j l r) :
    ∃ u ∈ Ioo (0:ℝ) 1, (1-u)*area i j l + u*area i j r = 0 := by
  obtain ⟨t,_,u,hu,e⟩ := h
  exact ⟨u,hu,by rw [← along,← e,collinear]⟩

theorem Meet.right_neg (h : Meet i j l r) (hl : 0 < area i j l) :
    area i j r < 0 := by
  obtain ⟨u,hu,e⟩ := h.line
  by_contra! no
  exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hu.2) hl)
    (mul_nonneg hu.1.le no)).ne' e

theorem Meet.left_pos (h : Meet i j l r) (hr : area i j r < 0) :
    0 < area i j l := by
  obtain ⟨u,hu,e⟩ := h.line
  by_contra! no
  exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu.2.le) no)
    (mul_neg_of_pos_of_neg hu.1 hr)).ne e

theorem Meet.from_face (h : Meet i j l r) (a : 0 < area l i r) :
    0 < area i j l ∧ area i j r < 0 := by
  obtain ⟨t,ht,u,hu,e⟩ := h
  have id : t * area i j l = u * area l i r := by
    have e' := congrArg (area l i) e
    rw [along,along,repeatRight,repeatLeft,← rotate l i j] at e'
    linarith only [e']
  have hl := pos_of_mul_pos_right (id.symm ▸ mul_pos hu.1 a : 0 < t * area i j l) ht.1.le
  exact ⟨hl,Meet.right_neg ⟨t,ht,u,hu,e⟩ hl⟩

/-- A straight ray that meets an edge between two points of the same closed
half-plane stays in that half-plane up to and beyond the intersection. -/
theorem Meet.height {a : Plane} (h : Meet i j l r)
    (hl : 0 ≤ area i a l) (hr : 0 ≤ area i a r) : 0 ≤ area i a j := by
  obtain ⟨t,ht,u,hu,e⟩ := h
  have id := congrArg (area i a) e
  rw [along,along,repeatLeft,mul_zero,zero_add] at id
  exact nonneg_of_mul_nonneg_right (id.symm ▸ blend ⟨hu.1.le,hu.2.le⟩ hl hr :
    0 ≤ t*area i a j) ht.1

end UltrametricPotentials.Moments
