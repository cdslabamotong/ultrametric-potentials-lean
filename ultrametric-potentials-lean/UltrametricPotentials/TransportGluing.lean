import TransportPlans

/-! Glue two transport plans through a common marginal, including its zero entries. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Transport
open Finset

variable {n : ℕ} {μ ν ξ : Weights n} {b p q : Table n}

def bridge (p q : Table n) (ν : Weights n) (i j k : Fin n) : ℝ :=
  p i j * q j k / ν j

def glue (p q : Table n) (ν : Weights n) : Table n :=
  fun i k => ∑ j, bridge p q ν i j k

theorem bridge_nonneg (hp : p ∈ plans μ ν) (hq : q ∈ plans ν ξ) (i j k : Fin n) :
    0 ≤ bridge p q ν i j k :=
  div_nonneg (mul_nonneg (hp.1 i j) (hq.1 j k)) ((hp.1 i j).trans (le_column hp i j))

theorem bridge_left (hp : p ∈ plans μ ν) (hq : q ∈ plans ν ξ) (i j : Fin n) :
    ∑ k, bridge p q ν i j k = p i j := by
  unfold bridge
  simp only [div_eq_mul_inv]
  rw [← sum_mul, ← mul_sum, hq.2.1]
  by_cases e : ν j = 0
  · have z := le_antisymm ((le_column hp i j).trans_eq e) (hp.1 i j)
    simp [z]
  · rw [mul_assoc, mul_inv_cancel₀ e, mul_one]

theorem bridge_right (hp : p ∈ plans μ ν) (hq : q ∈ plans ν ξ) (j k : Fin n) :
    ∑ i, bridge p q ν i j k = q j k := by
  unfold bridge
  simp only [div_eq_mul_inv]
  rw [← sum_mul, ← sum_mul, hp.2.2, mul_comm (ν j) (q j k)]
  by_cases e : ν j = 0
  · have z := le_antisymm ((le_row hq j k).trans_eq e) (hq.1 j k)
    simp [z]
  · rw [mul_assoc, mul_inv_cancel₀ e, mul_one]

theorem glue_mem (hp : p ∈ plans μ ν) (hq : q ∈ plans ν ξ) : glue p q ν ∈ plans μ ξ := by
  refine ⟨fun i k => sum_nonneg fun j _ => bridge_nonneg hp hq i j k, fun i => ?_, fun k => ?_⟩
  · unfold glue
    rw [sum_comm]
    simp only [bridge_left hp hq, hp.2.1]
  · unfold glue
    rw [sum_comm]
    simp only [bridge_right hp hq, hq.2.2]

theorem cost_glue (tri : ∀ i j k, b i k ≤ b i j + b j k)
    (hp : p ∈ plans μ ν) (hq : q ∈ plans ν ξ) :
    cost b (glue p q ν) ≤ cost b p + cost b q := by
  calc
    _ = ∑ i, ∑ k, ∑ j, b i k * bridge p q ν i j k := by simp only [cost, glue, mul_sum]
    _ ≤ ∑ i, ∑ k, ∑ j, (b i j + b j k) * bridge p q ν i j k :=
      sum_le_sum fun i _ => sum_le_sum fun k _ => sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (tri i j k) (bridge_nonneg hp hq i j k)
    _ = cost b p + cost b q := by
      simp only [add_mul, sum_add_distrib]
      congr 1
      · apply sum_congr rfl
        intro i _
        rw [sum_comm]
        simp only [← mul_sum, bridge_left hp hq]
      · rw [sum_comm]
        unfold cost
        rw [sum_comm (f := fun j k => b j k * q j k)]
        apply sum_congr rfl
        intro k _
        rw [sum_comm]
        simp only [← mul_sum, bridge_right hp hq]

theorem W1_triangle (u : PositiveUltra b) (hμ : Probability μ)
    (hν : Probability ν) (hξ : Probability ξ) : W1 b μ ξ ≤ W1 b μ ν + W1 b ν ξ := by
  obtain ⟨p, hp, cp⟩ := W1_attained b hμ hν
  obtain ⟨q, hq, cq⟩ := W1_attained b hν hξ
  have tri (i j k : Fin n) : b i k ≤ b i j + b j k :=
    (u.tri i j k).trans (max_le_add_of_nonneg (u.nonneg _ _) (u.nonneg _ _))
  rw [← cp, ← cq]
  exact (W1_le_cost b hμ hξ (glue_mem hp hq)).trans (cost_glue tri hp hq)

end UltrametricPotentials.Transport
