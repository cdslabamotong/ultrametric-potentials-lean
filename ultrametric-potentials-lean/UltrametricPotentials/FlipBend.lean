import FlipWeights
/-! Affine interpolation on a face and an exact test using one-sided
slopes along an arbitrary transversal. The interpolation extends to the
whole plane so extrapolating to the opposite corner is well-defined. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Reduce
open scoped Classical
variable {a b c d i j x y z : Plane} {s t u : ℝ} {w : Plane → ℝ}


def interp (w : Plane → ℝ) (a b c x : Plane) : ℝ :=
  (area b c x * w a + area c a x * w b + area a b x * w c) / area a b c

theorem interp_along (w : Plane → ℝ) (a b c x y : Plane) (t : ℝ) :
    interp w a b c (point x y t) =
      (1-t) * interp w a b c x + t * interp w a b c y := by
  simp only [interp,along]; ring

theorem interp_nodes (h : 0 < area a b c) (w : Plane → ℝ) :
    interp w a b c a = w a ∧ interp w a b c b = w b ∧ interp w a b c c = w c := by
  simp only [interp,rotate a b c,rotate b c a,repeatLeft,repeatRight,zero_mul,add_zero,
    zero_add,mul_div_cancel_left₀ _ h.ne',and_self]

theorem defect_extrapolate (h : 0 < area a b c) (w : Plane → ℝ) (d : Plane) :
    defect w a b c d = area a b c * (interp w a b c d - w d) := by
  unfold defect interp
  rw [rotate d b c,rotate d c a,flipRight a b d]
  field_simp

theorem interp_defect_zero (w : Plane → ℝ) (a b c x y z d : Plane) :
    defect (interp w a b c) x y z d = 0 := by
  have e (i j : Plane) := signed_identity x y z d i j
  simp only [defect,interp,div_eq_mul_inv] at e ⊢
  linear_combination (w a * (area a b c)⁻¹) * e b c +
    (w b * (area a b c)⁻¹) * e c a + (w c * (area a b c)⁻¹) * e a b

theorem jump (h : PairPos a b c d) (w : Plane → ℝ) (x : Plane) :
    area a d b * (interp w a b c x - interp w a d b x) =
      area b a x * (interp w a b c d - w d) := by
  have id := interp_defect_zero w a b c a d b x
  have val := interp_nodes h.abc w
  unfold defect at id
  rw [val.1,val.2.1,← rotate x d b,← rotate x b a,flipRight a d x] at id
  have e : area a d b * interp w a d b x =
      area d b x * w a + area b a x * w d + area a d x * w b :=
    mul_div_cancel₀ _ h.adb.ne'
  rw [mul_sub,e]
  linarith only [id]

theorem seam_equal (h : PairPos a b c d) (w : Plane → ℝ) (onLine : area b a x = 0) :
    interp w a b c x = interp w a d b x := by
  have e := jump h w x
  rw [onLine,zero_mul] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left h.adb.ne')

theorem after_iff (h : PairPos a b c d) (after : 0 < area b a x) (w : Plane → ℝ) :
    interp w a d b x < interp w a b c x ↔ 0 < defect w a b c d := by
  rw [defect_extrapolate h.abc w d,← sub_pos,
    ← mul_pos_iff_of_pos_left h.adb,jump h w x,mul_pos_iff_of_pos_left after,
    mul_pos_iff_of_pos_left h.abc]

/-- The denominator is the change in the common chord parameter. -/
def slope (f : Plane → ℝ) (i j : Plane) (s t : ℝ) :=
  (f (point i j t) - f (point i j s)) / (t - s)

theorem slope_affine (w : Plane → ℝ) (a b c i j : Plane) (lt : s < t) :
    slope (interp w a b c) i j s t = interp w a b c j - interp w a b c i := by
  unfold slope
  rw [interp_along,interp_along]
  apply (div_eq_iff (sub_pos.mpr lt).ne').mpr
  ring

theorem bend_iff (h : PairPos a b c d) (w : Plane → ℝ)
    (st : s < t) (tu : t < u) (onLine : area b a (point i j t) = 0)
    (after : 0 < area b a (point i j u)) :
    slope (interp w a d b) i j t u < slope (interp w a b c) i j s t ↔
      0 < defect w a b c d := by
  rw [slope_affine w a b c i j st,← slope_affine w a b c i j tu]
  unfold slope
  rw [seam_equal h w onLine,div_lt_div_iff_of_pos_right (sub_pos.mpr tu),
    sub_lt_sub_iff_right,after_iff h after]

/-- A strict downward bend suffices to certify the local flip. -/
theorem bend_flip (h : PairPos a b c d) (st : s < t) (tu : t < u)
    (onLine : area b a (point i j t) = 0) (after : 0 < area b a (point i j u))
    (down : slope (interp (height i j) a d b) i j t u <
      slope (interp (height i j) a b c) i j s t) :
    ConvexQuad a b c d ∧ pairCost (height i j) d c a b < pairCost (height i j) a b c d := by
  have g := (bend_iff h _ st tu onLine after).mp down
  exact ⟨convex_of_defect h g,drop_of_defect h g⟩

end UltrametricPotentials.Moments.Flip
