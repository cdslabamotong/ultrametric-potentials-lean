import TransportComparison

/-! Retain common mass on the diagonal and transport precisely the excess. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Transport
open Finset
variable {n : ℕ} {μ ν : Weights n} {b : Table n} {d : ℝ}

def excess (μ ν : Weights n) (i : Fin n) : ℝ := μ i - min (μ i) (ν i)

def moved (μ ν : Weights n) : ℝ := ∑ i, excess μ ν i

def excessPlan (μ ν : Weights n) : Table n := fun i j =>
  (if i = j then min (μ i) (ν i) else 0) + excess μ ν i * excess ν μ j / moved μ ν

theorem excess_nonneg (μ ν : Weights n) (i : Fin n) : 0 ≤ excess μ ν i :=
  sub_nonneg.mpr (min_le_left _ _)

theorem moved_nonneg (μ ν : Weights n) : 0 ≤ moved μ ν :=
  sum_nonneg fun i _ => excess_nonneg μ ν i

theorem moved_symm (hμ : Probability μ) (hν : Probability ν) : moved μ ν = moved ν μ := by
  unfold moved excess
  rw [sum_sub_distrib, sum_sub_distrib, hμ.2, hν.2]
  simp only [min_comm]

theorem moved_eq_half (hμ : Probability μ) (hν : Probability ν) :
    moved μ ν = (∑ i, |(μ - ν) i|) / 2 := by
  have h : moved μ ν + moved ν μ = ∑ i, |(μ - ν) i| := by
    unfold moved
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold excess
    rw [Pi.sub_apply]
    rcases le_total (μ i) (ν i) with e | e
    · rw [min_eq_left e, min_eq_right e, abs_of_nonpos (sub_nonpos.mpr e)]
      ring
    · rw [min_eq_right e, min_eq_left e, abs_of_nonneg (sub_nonneg.mpr e)]
      ring
  rw [← moved_symm hμ hν] at h
  linarith

theorem excess_normalize (μ ν : Weights n) (i : Fin n) :
    excess μ ν i * moved μ ν / moved μ ν = excess μ ν i := by
  by_cases h : moved μ ν = 0
  · have z : excess μ ν i = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun k _ => excess_nonneg μ ν k)).mp h i (mem_univ _)
    simp [z]
  · exact mul_div_cancel_right₀ _ h

theorem excessPlan_mem (hμ : Probability μ) (hν : Probability ν) :
    excessPlan μ ν ∈ plans μ ν := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · apply add_nonneg
    · split
      · exact le_min (hμ.1 i) (hν.1 i)
      · exact le_rfl
    · exact div_nonneg (mul_nonneg (excess_nonneg μ ν i) (excess_nonneg ν μ j))
        (moved_nonneg μ ν)
  · have e : ∑ j, excess μ ν i * excess ν μ j / moved μ ν = excess μ ν i := by
      simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum]
      change excess μ ν i * moved ν μ * _ = _
      rw [← moved_symm hμ hν, ← div_eq_mul_inv, excess_normalize]
    unfold excessPlan
    rw [sum_add_distrib, e]
    simp [excess]
  · have e : ∑ i, excess μ ν i * excess ν μ j / moved μ ν = excess ν μ j := by
      simp only [div_eq_mul_inv, ← sum_mul]
      change moved μ ν * excess ν μ j * _ = _
      rw [moved_symm hμ hν, mul_comm (moved ν μ), ← div_eq_mul_inv, excess_normalize]
    unfold excessPlan
    rw [sum_add_distrib, e]
    simp [excess, min_comm]

theorem excessPlan_diag (μ ν : Weights n) (i : Fin n) :
    excessPlan μ ν i i = min (μ i) (ν i) := by
  unfold excessPlan excess
  rcases le_total (μ i) (ν i) with e | e
  · simp [min_eq_left e]
  · simp [min_eq_left e]

theorem excessPlan_cost (u : PositiveUltra b) (hμ : Probability μ) (hν : Probability ν)
    (hd : ∀ i j, i ≠ j → b i j = d) :
    cost b (excessPlan μ ν) = d * moved μ ν := by
  have hp := excessPlan_mem hμ hν
  unfold cost moved
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  have e (j : Fin n) : b i j * excessPlan μ ν i j =
      d * (excessPlan μ ν i j - if i = j then min (μ i) (ν i) else 0) := by
    by_cases h : i = j
    · subst j
      rw [u.diag, excessPlan_diag, if_pos rfl, sub_self, mul_zero, zero_mul]
    · rw [hd i j h, if_neg h, sub_zero]
  simp only [e, ← mul_sum, sum_sub_distrib, hp.2.1]
  simp [excess]

theorem W1_equidistant (hn : 2 ≤ n) (u : PositiveUltra b)
    (hμ : Probability μ) (hν : Probability ν) (hd : ∀ i j, i ≠ j → b i j = d) :
    W1 b μ ν = cutNorm b (μ - ν) ∧
    W1 b μ ν = d / 2 * ∑ i, |(μ - ν) i| ∧ cost b (excessPlan μ ν) = W1 b μ ν := by
  have hc := cutNorm_equidistant hn u (diff_sum hμ hν) hd
  have eq : cost b (excessPlan μ ν) = cutNorm b (μ - ν) := by
    rw [hc, excessPlan_cost u hμ hν hd, moved_eq_half hμ hν]
    ring
  have e := le_antisymm ((W1_le_cost b hμ hν (excessPlan_mem hμ hν)).trans_eq eq)
    (cutNorm_le_W1 hn u hμ hν)
  exact ⟨e, e.trans hc, eq.trans e.symm⟩

end UltrametricPotentials.Transport
