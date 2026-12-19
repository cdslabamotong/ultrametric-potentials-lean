import OverlapCheck
/-! The old ordered triangles are ABC and ADB. The new ordered triangles
are DCA and DBC. The weights are prescribed at developed vertices. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Reduce
open scoped Classical
variable {a b c d i j x y z : Plane} {s t u : ℝ} {w : Plane → ℝ}

/-- Opposite sides of the shared edge, in the chosen orientation. -/
structure PairPos (a b c d : Plane) : Prop where
  abc : 0 < area a b c
  adb : 0 < area a d b

/-- Both triangulations consist of strictly positive triangles. -/
structure ConvexQuad (a b c d : Plane) : Prop extends PairPos a b c d where
  dca : 0 < area d c a
  dbc : 0 < area d b c

/-- This uses actual triangle area, half the absolute determinant. -/
def weight (w : Plane → ℝ) (a b c : Plane) : ℝ :=
  |area a b c| / 2 * (w a + w b + w c)

def pairCost (w : Plane → ℝ) (a b c d : Plane) : ℝ :=
  weight w a b c + weight w a d b

def height (i j x : Plane) := |area i j x|

/-- Twice the oriented old-minus-new potential difference. -/
def defect (w : Plane → ℝ) (a b c d : Plane) : ℝ :=
  area d b c * w a + area d c a * w b - area a d b * w c - area a b c * w d

theorem rotate_weight (w : Plane → ℝ) (a b c : Plane) : weight w b c a = weight w a b c := by
  rw [weight,weight,rotate]; ring

theorem total_area (a b c d : Plane) :
    area a b c + area a d b = area d c a + area d b c := by
  simp only [area,Tight.orient]; ring

theorem signed_identity (a b c d i j : Plane) :
    defect (area i j) a b c d = 0 := by
  simp only [defect,area,Tight.orient]; ring

theorem cost_identity (h : ConvexQuad a b c d) (w : Plane → ℝ) :
    pairCost w a b c d - pairCost w d c a b = defect w a b c d / 2 := by
  unfold pairCost weight defect
  rw [abs_of_pos h.abc,abs_of_pos h.adb,abs_of_pos h.dca,abs_of_pos h.dbc]
  linear_combination (w a + w b + w c + w d) / 2 * total_area a b c d

/-- If a weighted average of absolute heights strictly exceeds the absolute
value of the corresponding signed average, both coefficients are positive. -/
theorem both_positive {p q r v : ℝ} (h : |p*r + q*v| < p*|r| + q*|v|) :
    0 < p ∧ 0 < q := by
  have hp := (le_abs_self (p*r+q*v)).trans_lt h
  have hn := (neg_le_abs (p*r+q*v)).trans_lt h
  rcases le_total 0 r with hr|hr <;> rcases le_total 0 v with hv|hv
  · rw [abs_of_nonneg hr,abs_of_nonneg hv] at hp
    exact (lt_irrefl _ hp).elim
  · rw [abs_of_nonneg hr,abs_of_nonpos hv] at hp hn
    exact ⟨pos_of_mul_pos_left (by linarith : 0 < p*r) hr,
      pos_of_mul_pos_left (by linarith : 0 < q*(-v)) (neg_nonneg.mpr hv)⟩
  · rw [abs_of_nonpos hr,abs_of_nonneg hv] at hp hn
    exact ⟨pos_of_mul_pos_left (by linarith : 0 < p*(-r)) (neg_nonneg.mpr hr),
      pos_of_mul_pos_left (by linarith : 0 < q*v) hv⟩
  rw [abs_of_nonpos hr,abs_of_nonpos hv] at hn
  linarith

/-- A strict defect for absolute height proves flippability, without
assuming convexity of the two-face patch or general position of I,J. -/
theorem convex_of_defect (h : PairPos a b c d) (g : 0 < defect (height i j) a b c d) :
    ConvexQuad a b c d := by
  have id := signed_identity a b c d i j
  unfold defect at id
  have l : area d b c * area i j a + area d c a * area i j b =
      area a d b * area i j c + area a b c * area i j d := by linarith only [id]
  have k : |area d b c * area i j a + area d c a * area i j b| <
      area d b c * |area i j a| + area d c a * |area i j b| := by
    rw [l]
    apply lt_of_le_of_lt (abs_add_le _ _)
    rw [abs_mul,abs_mul,abs_of_pos h.adb,abs_of_pos h.abc]
    unfold defect height at g
    linarith only [g]
  exact ⟨h,(both_positive k).2,(both_positive k).1⟩

theorem drop_of_defect (h : PairPos a b c d) (g : 0 < defect (height i j) a b c d) :
    pairCost (height i j) d c a b < pairCost (height i j) a b c d := by
  apply sub_pos.mp
  rw [cost_identity (convex_of_defect h g)]
  exact half_pos g

end UltrametricPotentials.Moments.Flip
