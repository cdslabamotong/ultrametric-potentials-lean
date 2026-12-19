import TransportMetric

/-! The cut norm is bounded by transport. No metric duality theorem is needed. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Transport
open Finset Moments.Flip
variable {n : ℕ} {μ ν g : Weights n} {p b : Table n}

theorem pairing_plan (g : Weights n) (hp : p ∈ plans μ ν) :
    pairing g (μ - ν) = ∑ i, ∑ j, (g i - g j) * p i j := by
  simp only [pairing, Pi.sub_apply, sub_mul, mul_sub, sum_sub_distrib]
  rw [sum_comm (f := fun i j => g j * p i j)]
  simp only [← mul_sum, hp.2.1, hp.2.2]

theorem pairing_le_cost (hg : ∀ i j, |g i - g j| ≤ b i j) (hp : p ∈ plans μ ν) :
    |pairing g (μ - ν)| ≤ cost b p := by
  rw [pairing_plan g hp]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
  rw [abs_mul, abs_of_nonneg (hp.1 i j)]
  exact mul_le_mul_of_nonneg_right (hg i j) (hp.1 i j)

theorem pairing_le_W1 (hμ : Probability μ) (hν : Probability ν)
    (hg : ∀ i j, |g i - g j| ≤ b i j) : |pairing g (μ - ν)| ≤ W1 b μ ν := by
  obtain ⟨p, hp, e⟩ := W1_attained b hμ hν
  exact (pairing_le_cost hg hp).trans_eq e

theorem cutNorm_le_cost (hn : 2 ≤ n) (u : PositiveUltra b) (hp : p ∈ plans μ ν) :
    cutNorm b (μ - ν) ≤ cost b p := by
  obtain ⟨D, e⟩ := (cutNorm_max hn b (μ - ν)).1
  rw [← e]
  exact pairing_le_cost (signed_segment_bound u D) hp

theorem cutNorm_le_W1 (hn : 2 ≤ n) (u : PositiveUltra b)
    (hμ : Probability μ) (hν : Probability ν) :
    cutNorm b (μ - ν) ≤ W1 b μ ν := by
  obtain ⟨p, hp, e⟩ := W1_attained b hμ hν
  exact (cutNorm_le_cost hn u hp).trans_eq e

theorem WassersteinPoint.cut_distance_le {D : LabelMetric n} (x y : WassersteinPoint D) :
    dist x.mass y.mass ≤ dist x y :=
  cutNorm_le_W1 D.size D.ultra x.prob y.prob

theorem diff_sum (hμ : Probability μ) (hν : Probability ν) : ∑ i, (μ - ν) i = 0 := by
  simp only [Pi.sub_apply, sum_sub_distrib, hμ.2, hν.2, sub_self]

end UltrametricPotentials.Transport
