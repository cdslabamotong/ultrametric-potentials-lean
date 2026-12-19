import WeightedMetric
/-!
# Compactness and quadratic comparison for the weighted product

The product segment applies the same parameter in every factor. Its
comparison inequality is the positive linear combination of the factor
inequalities.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Intrinsic
open Finset Filter Topology
open scoped Classical
variable {ι : Type*} {F : ι → Type*} {w : ι → ℝ} {hw : ∀ i, 0 < w i}

namespace WeightedProduct
variable [Fintype ι] [∀ i, MetricSpace (F i)]

theorem continuous_pack :
    Continuous (fun a : ∀ i, F i => (⟨a⟩ : WeightedProduct F w hw)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h : Continuous (fun b : ∀ i, F i =>
      Real.sqrt (∑ i, w i * dist (b i) (a i) ^ 2)) :=
    (continuous_finset_sum univ (fun i _ =>
      continuous_const.mul (((continuous_apply i).dist continuous_const).pow 2))).sqrt
  have e : Real.sqrt (∑ i, w i * dist (a i) (a i) ^ 2) = 0 := by simp
  exact e ▸ (h.tendsto a)

theorem continuous_eval (i : ι) :
    Continuous (fun a : WeightedProduct F w hw => a.val i) := by
  apply Metric.continuous_iff.mpr
  intro x ε hε
  have h := Real.sqrt_pos.mpr (hw i)
  refine ⟨Real.sqrt (w i) * ε, mul_pos h hε, ?_⟩
  intro y hy
  exact lt_of_mul_lt_mul_left ((projection_bound y x i).trans_lt hy) h.le

instance compact [∀ i, CompactSpace (F i)] : CompactSpace (WeightedProduct F w hw) := by
  have onto : Function.Surjective (fun a : ∀ i, F i => (⟨a⟩ : WeightedProduct F w hw)) :=
    fun x => ⟨x.val,rfl⟩
  exact ⟨by
    rw [← Set.range_eq_univ.mpr onto,← Set.image_univ]
    exact isCompact_univ.image continuous_pack⟩

variable (G : ∀ i, CAT (F i))

def segment (x y : WeightedProduct F w hw) (t : ℝ) : WeightedProduct F w hw :=
  ⟨fun i => (G i).seg (x.val i) (y.val i) t⟩

theorem speed (x y : WeightedProduct F w hw) (s t : ℝ)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (segment G x y s) (segment G x y t) = |s-t| * dist x y := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
  rw [dist_sq,mul_pow,dist_sq,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [segment,(G i).speed _ _ _ _ hs ht]
  ring

theorem comparison (x y z : WeightedProduct F w hw) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist z (segment G x y t)^2 ≤ (1-t)*dist z x^2 + t*dist z y^2 - t*(1-t)*dist x y^2 := by
  rw [dist_sq,dist_sq,dist_sq,dist_sq,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  refine (mul_le_mul_of_nonneg_left
    ((G i).cn (x.val i) (y.val i) (z.val i) t ht) (hw i).le).trans_eq ?_
  ring

def cat : CAT (WeightedProduct F w hw) where
  seg := segment G
  start := by intro x y; simp [segment,CAT.start]
  stop := by intro x y; simp [segment,CAT.stop]
  speed := speed G
  cn := comparison G

theorem seg_apply (x y : WeightedProduct F w hw) (t : ℝ) (i : ι) :
    ((cat G).seg x y t).val i = (G i).seg (x.val i) (y.val i) t := rfl

/-- Any point at the prescribed two distances has the required
coordinate in every factor, including a constant factor. -/
theorem at_apply {x y z : WeightedProduct F w hw} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (ha : dist x z = t * dist x y) (hb : dist z y = (1-t) * dist x y) (i : ι) :
    z.val i = (G i).seg (x.val i) (y.val i) t := by
  rw [← (cat G).on_segment ht ha hb]
  rfl

end WeightedProduct
end UltrametricPotentials.Intrinsic
