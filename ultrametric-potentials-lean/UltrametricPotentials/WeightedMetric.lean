import IntrinsicCAT
import Mathlib.Data.Real.Sqrt
/-!
# The finite dependent product with a weighted Euclidean metric

The wrapper keeps the new metric separate from the usual metric on
a space of functions. Strict positivity is needed for separation.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Intrinsic
open Finset Filter Topology
open scoped Classical
variable {ι : Type*} {F : ι → Type*} {w : ι → ℝ} {hw : ∀ i, 0 < w i}

/-- A tuple indexed by a fixed positive weight vector. -/
structure WeightedProduct (F : ι → Type*) (w : ι → ℝ) (_hw : ∀ i, 0 < w i) where
  val : ∀ i, F i

namespace WeightedProduct
variable [Fintype ι]

theorem cauchy (hw : ∀ i, 0 < w i) (a b : ι → ℝ) :
    ∑ i, w i * (a i * b i) ≤
      Real.sqrt (∑ i, w i * a i ^ 2) * Real.sqrt (∑ i, w i * b i ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => Real.sqrt (w i) * a i)
    (fun i => Real.sqrt (w i) * b i)
  have e (i : ι) : Real.sqrt (w i) * a i * (Real.sqrt (w i) * b i) = w i * (a i * b i) := by
    rw [mul_mul_mul_comm,← pow_two,Real.sq_sqrt (hw i).le]
  simpa only [e,mul_pow,Real.sq_sqrt (hw _).le] using h

variable [∀ i, MetricSpace (F i)]

def d (x y : WeightedProduct F w hw) :=
  Real.sqrt (∑ i, w i * dist (x.val i) (y.val i) ^ 2)

theorem d_sq (x y : WeightedProduct F w hw) :
    d x y ^ 2 = ∑ i, w i * dist (x.val i) (y.val i) ^ 2 :=
  Real.sq_sqrt (sum_nonneg (fun i _ => mul_nonneg (hw i).le (sq_nonneg _)))

theorem term (x y : WeightedProduct F w hw) (i : ι) :
    w i * dist (x.val i) (y.val i) ^ 2 ≤ d x y ^ 2 := by
  rw [d_sq]
  exact single_le_sum (f := fun j => w j * dist (x.val j) (y.val j) ^ 2)
    (fun j _ => mul_nonneg (hw j).le (sq_nonneg _)) (mem_univ i)

theorem separates (x y : WeightedProduct F w hw) (e : d x y = 0) : x = y := by
  have h : x.val = y.val := by
    funext i
    have b := term x y i
    rw [e,zero_pow (by decide : 2 ≠ 0)] at b
    apply dist_eq_zero.mp
    apply sq_eq_zero_iff.mp
    exact le_antisymm (nonpos_of_mul_nonpos_right b (hw i)) (sq_nonneg _)
  exact congrArg (fun v => (⟨v⟩ : WeightedProduct F w hw)) h

theorem triangle (x y z : WeightedProduct F w hw) : d x z ≤ d x y + d y z := by
  let a := fun i => dist (x.val i) (y.val i)
  let b := fun i => dist (y.val i) (z.val i)
  have h : ∑ i, w i * (a i * b i) ≤ d x y * d y z := cauchy hw a b
  have nn (u v : WeightedProduct F w hw) : 0 ≤ d u v := Real.sqrt_nonneg _
  apply (sq_le_sq₀ (nn x z) (add_nonneg (nn x y) (nn y z))).mp
  rw [d_sq,add_sq,d_sq,d_sq]
  calc
    _ ≤ ∑ i, w i * (a i + b i) ^ 2 := by
      apply sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg
        (dist_triangle _ (y.val i) _) 2) (hw i).le
    _ = (∑ i, w i * a i ^ 2) + 2 * (∑ i, w i * (a i * b i)) + ∑ i, w i * b i ^ 2 := by
      rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ _ := by
      rw [mul_assoc 2 (d x y)]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h zero_le_two)) le_rfl

instance metric : MetricSpace (WeightedProduct F w hw) where
  dist := d
  dist_self := by intro x; simp [d]
  dist_comm := by intro x y; unfold d; simp only [dist_comm (x.val _) (y.val _)]
  dist_triangle := triangle
  eq_of_dist_eq_zero := fun h => separates _ _ h

theorem dist_sq (x y : WeightedProduct F w hw) :
    dist x y ^ 2 = ∑ i, w i * dist (x.val i) (y.val i) ^ 2 := d_sq x y

theorem projection_bound (x y : WeightedProduct F w hw) (i : ι) :
    Real.sqrt (w i) * dist (x.val i) (y.val i) ≤ dist x y := by
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg) dist_nonneg).mp
  rw [mul_pow,Real.sq_sqrt (hw i).le]
  exact term x y i

/-- Only this estimate requires normalization of the weights. -/
theorem mean_bound (x y : WeightedProduct F w hw) (one : ∑ i, w i = 1) :
    ∑ i, w i * dist (x.val i) (y.val i) ≤ dist x y := by
  have h := cauchy hw (fun _ => 1) (fun i => dist (x.val i) (y.val i))
  simpa only [one_mul,one_pow,mul_one,one,Real.sqrt_one] using h

end WeightedProduct
end UltrametricPotentials.Intrinsic
