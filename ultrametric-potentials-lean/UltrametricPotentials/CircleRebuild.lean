import StressVariation
import Mathlib.Data.Real.Sqrt

/-!
# Realizing a triangle with a prescribed base and two squared radii

The original oriented area selects one of the two circle intersections.
The discriminant is the square of the oriented double area.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Perturb
open Filter Topology

def proj (a b : Plane) (r s : ℝ) := (distSq a b + r - s) / 2

def disc (a b : Plane) (r s : ℝ) := distSq a b * r - proj a b r s ^ 2

def signedRoot (e x : ℝ) := if e < 0 then -Real.sqrt x else Real.sqrt x

def inFrame (a b : Plane) (c h : ℝ) : Plane :=
  (a.1 + (c*(b.1-a.1) - h*(b.2-a.2)) / distSq a b,
   a.2 + (c*(b.2-a.2) + h*(b.1-a.1)) / distSq a b)

def rebuild (a b : Plane) (r s e : ℝ) : Plane :=
  inFrame a b (proj a b r s) (signedRoot e (disc a b r s))

theorem disc_original (a b x : Plane) :
    disc a b (distSq a x) (distSq b x) = area a b x ^ 2 := by
  unfold disc proj distSq area Tight.orient
  ring

theorem positive_base {a b x : Plane} (h : area a b x ≠ 0) : 0 < distSq a b := by
  have hn : 0 ≤ distSq a b := add_nonneg (sq_nonneg _) (sq_nonneg _)
  exact hn.lt_of_ne (fun eq => h (by rw [Intrinsic.zero_dist eq.ge,repeatPair]))

theorem signed_sq (e : ℝ) {x : ℝ} (hx : 0 ≤ x) : signedRoot e x ^ 2 = x := by
  unfold signedRoot
  split <;> simp [Real.sq_sqrt hx]

theorem signed_original (e : ℝ) : signedRoot e (e^2) = e := by
  unfold signedRoot
  rw [Real.sqrt_sq_eq_abs]
  split
  · rename_i h; rw [abs_of_neg h,neg_neg]
  · rename_i h; rw [abs_of_nonneg (not_lt.mp h)]

theorem frame_left {a b : Plane} (h : distSq a b ≠ 0) (c v : ℝ) :
    distSq a b * distSq a (inFrame a b c v) = c^2 + v^2 := by
  have id : (c*(b.1-a.1) - v*(b.2-a.2))^2 + (c*(b.2-a.2) + v*(b.1-a.1))^2 =
      distSq a b * (c^2+v^2) := by unfold distSq; ring
  let u := c*(b.1-a.1) - v*(b.2-a.2)
  let w := c*(b.2-a.2) + v*(b.1-a.1)
  change distSq a b * ((a.1 - (a.1+u/distSq a b))^2 + (a.2 - (a.2+w/distSq a b))^2) = _
  have cancel (x y : ℝ) : x - (x+y) = -y := by ring
  unfold u w
  rw [cancel,cancel,neg_sq,neg_sq,div_pow,div_pow,← add_div,id]
  rw [← mul_div_assoc,← mul_assoc,← sq,mul_div_cancel_left₀ _ (pow_ne_zero 2 h)]

theorem frame_difference {a b : Plane} (h : distSq a b ≠ 0) (c v : ℝ) :
    distSq b (inFrame a b c v) - distSq a (inFrame a b c v) = distSq a b - 2*c := by
  have aux : (b.1-a.1)*((c*(b.1-a.1) - v*(b.2-a.2))/distSq a b) +
      (b.2-a.2)*((c*(b.2-a.2) + v*(b.1-a.1))/distSq a b) = c := by
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_eq_iff h]
    unfold distSq
    ring
  have e (x : Plane) :
      distSq b x - distSq a x = distSq a b -
        2*((b.1-a.1)*(x.1-a.1) + (b.2-a.2)*(x.2-a.2)) := by unfold distSq; ring
  rw [e]
  simp only [inFrame,add_sub_cancel_left,aux]

theorem rebuild_spec {a b : Plane} {r s : ℝ} (e : ℝ)
    (base : 0 < distSq a b) (good : 0 ≤ disc a b r s) :
    distSq a (rebuild a b r s e) = r ∧ distSq b (rebuild a b r s e) = s := by
  unfold rebuild
  have eq := frame_left base.ne' (proj a b r s) (signedRoot e (disc a b r s))
  rw [signed_sq e good,disc,add_sub_cancel] at eq
  have left : distSq a (inFrame a b (proj a b r s) (signedRoot e (disc a b r s))) = r :=
    mul_left_cancel₀ base.ne' eq
  refine ⟨left,?_⟩
  have diff := frame_difference base.ne' (proj a b r s) (signedRoot e (disc a b r s))
  rw [left,proj] at diff
  rw [proj]
  linarith only [diff]

theorem rebuild_original {a b x : Plane} (h : area a b x ≠ 0) :
    rebuild a b (distSq a x) (distSq b x) (area a b x) = x := by
  have hb := (positive_base h).ne'
  rw [rebuild,disc_original,signed_original]
  apply Prod.ext
  · simp only [inFrame]
    rw [← eq_sub_iff_add_eq',div_eq_iff hb]
    unfold proj distSq area Tight.orient
    ring
  · simp only [inFrame]
    rw [← eq_sub_iff_add_eq',div_eq_iff hb]
    unfold proj distSq area Tight.orient
    ring

end UltrametricPotentials.Moments.Perturb
