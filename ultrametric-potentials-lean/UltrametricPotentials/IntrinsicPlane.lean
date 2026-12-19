import Comparison

/-!
# Plane algebra for the intrinsic extension lemma

All vectors used at a proposed new source point are based at its development.
The functions below use the Euclidean quadratic form on the existing Plane.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Intrinsic

def dot (a b : Plane) : ℝ := a.1*b.1 + a.2*b.2
def sq (a : Plane) : ℝ := dot a a
def det (a b : Plane) : ℝ := a.1*b.2 - a.2*b.1
def lin (s t : ℝ) (a b : Plane) : Plane := (s*a.1+t*b.1, s*a.2+t*b.2)
def scale (s : ℝ) (a : Plane) : Plane := (s*a.1, s*a.2)
def rel (x a : Plane) : Plane := (a.1-x.1, a.2-x.2)

theorem sq_nn (a : Plane) : 0 ≤ sq a :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem dot_comm (a b : Plane) : dot a b = dot b a := by unfold dot; ring
theorem dot_lin (a b c : Plane) (s t : ℝ) :
    dot (lin s t a b) c = s*dot a c + t*dot b c := by simp only [dot, lin]; ring
theorem sq_lin (a b : Plane) (s t : ℝ) :
    sq (lin s t a b) = s^2*sq a + t^2*sq b + 2*s*t*dot a b := by
  simp only [sq, dot, lin]; ring
theorem sq_scale (a : Plane) (s : ℝ) : sq (scale s a) = s^2 * sq a := by
  simp only [sq,dot,scale]; ring
theorem dist_formula (a b : Plane) : distSq a b = sq a + sq b - 2*dot a b := by
  unfold distSq sq dot; ring
theorem dist_shift (x a b : Plane) : distSq (rel x a) (rel x b) = distSq a b := by
  simp only [distSq, rel]; ring
theorem dist_scale (s : ℝ) (a b : Plane) :
    distSq (scale s a) (scale s b) = s^2 * distSq a b := by
  simp only [scale, distSq]; ring
theorem det_sq (a b : Plane) : det a b ^ 2 + dot a b ^ 2 = sq a * sq b := by
  unfold det sq dot; ring
theorem det_swap (a b : Plane) : det b a = - det a b := by unfold det; ring
theorem det_left (a b : Plane) (s t : ℝ) :
    det (lin s t a b) b = s * det a b := by simp only [det,lin]; ring
theorem det_right (a b : Plane) (s t : ℝ) :
    det a (lin s t a b) = t * det a b := by simp only [det,lin]; ring
theorem lin_scale (s t k : ℝ) (a b : Plane) :
    scale k (lin s t a b) = lin (k*s) (k*t) a b := by
  apply Prod.ext <;> simp only [lin,scale] <;> ring
theorem lin_swap (s t : ℝ) (a b : Plane) : lin s t a b = lin t s b a := by
  apply Prod.ext <;> simp only [lin] <;> ring
theorem lin_comp (p q s t : ℝ) (a b : Plane) :
    lin p q a (lin s t a b) = lin (p+q*s) (q*t) a b := by
  apply Prod.ext <;> simp only [lin] <;> ring
theorem dist_convex (a b : Plane) (t : ℝ) :
    sq (lin (1-t) t a b) = (1-t)*sq a + t*sq b - t*(1-t)*distSq a b := by
  rw [sq_lin,dist_formula]; ring
theorem chord_identity (a b z : Plane) (t : ℝ) :
    distSq z (lin (1-t) t a b) =
    (1-t)*distSq z a + t*distSq z b - t*(1-t)*distSq a b := by
  simp only [distSq,lin]; ring
theorem zero_dist {a b : Plane} (h : distSq a b ≤ 0) : a = b := by
  unfold distSq at h
  apply Prod.ext
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg (a.1-b.1),sq_nonneg (a.2-b.2)]))
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg (a.1-b.1),sq_nonneg (a.2-b.2)]))

end UltrametricPotentials.Intrinsic
