import NormConsequences

/-!
# The sharp scalar estimate for a tight triangle, Draft 2, Section 3

Write a for the short side, c for the common length of the long sides,
U for the absolute base increment, and V for the absolute increment from
the base midpoint to the apex. Compatibility gives the single inequality
2 a V ≤ c (2 a - U). This treats the entire interval 0 ≤ U ≤ a.
-/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials

variable {n : ℕ} {b : Table n} {g : Weights n} {i j k : Fin n}

/-- Distinct compatible values have individually bounded magnitudes. -/
theorem Compatible.caps (hg : Compatible b g) (hne : g i ≠ g j) :
    2 * |g i| ≤ b i j ∧ 2 * |g j| ≤ b i j := by
  have h := hg i j hne
  exact ⟨(mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num : (0:ℝ) ≤ 2)).trans h,
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num : (0:ℝ) ≤ 2)).trans h⟩

/-- In particular, every cut potential contracts each individual segment. -/
theorem Compatible.diff_le (hg : Compatible b g) (u : PositiveUltra b) (i j : Fin n) :
    |g i - g j| ≤ b i j := by
  by_cases e : g i = g j
  · rw [e, sub_self, abs_zero]
    exact u.nonneg _ _
  obtain ⟨hi, hj⟩ := hg.caps e
  exact (abs_sub _ _).trans (by linarith)

theorem signed_segment_bound (u : PositiveUltra b) (D : Cut n) (i j : Fin n) :
    |signed b D i - signed b D j| ≤ b i j :=
  (signed_compatible u D).diff_le u i j

namespace Tight

/-- The square of the altitude, with the base chosen as a shortest side. -/
def altSq (a c : ℝ) : ℝ := c ^ 2 - a ^ 2 / 4

theorem altitude_lower {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    3 * c ^ 2 ≤ 4 * altSq a c := by
  unfold altSq
  linarith only [(sq_le_sq₀ ha.le (ha.le.trans hac)).mpr hac]

theorem altitude_pos {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    0 < altSq a c := by
  linarith only [altitude_lower ha hac, sq_pos_of_pos (ha.trans_le hac)]

/-- This identity in the base values is useful even when one of them is zero. -/
theorem base_sum_bound {x y a : ℝ} (hx : 2 * |x| ≤ a) (hy : 2 * |y| ≤ a) :
    |x + y| + |x - y| ≤ a := by
  have h₁ := le_abs_self x
  have h₂ := neg_le_abs x
  have h₃ := le_abs_self y
  have h₄ := neg_le_abs y
  rcases le_total 0 (x + y) with p | p <;>
    rcases le_total 0 (x - y) with q | q <;>
    simp only [abs_of_nonneg, abs_of_nonpos, p, q] <;> linarith

/-- When the base values differ, the apex differs from at least one of them.
This yields the second bound of the manuscript for every nonzero increment. -/
theorem nonconstant_base (hg : Compatible b g) (eq : b j k = b i k)
    (hne : g i ≠ g j) :
    2 * |g k - (g i + g j) / 2| + |g i - g j| ≤ b i j + b i k := by
  obtain ⟨hi, hj⟩ := hg.caps hne
  have hk : 2 * |g k| ≤ b i k := by
    by_cases e : g i = g k
    · have diff : g j ≠ g k := fun h => hne (e.trans h.symm)
      exact (hg.caps diff).2.trans eq.le
    · exact (hg.caps e).2
  have hb := base_sum_bound hi hj
  have hm := abs_sub (g k) ((g i + g j) / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hm
  linarith only [hk, hb, hm]

/-- A single linear upper envelope for V. No extra label restrictions enter. -/
theorem scaled_increment (u : PositiveUltra b) (hg : Compatible b g)
    (hac : b i j ≤ b i k) (eq : b j k = b i k) :
    2 * b i j * |g k - (g i + g j) / 2| ≤ b i k * (2 * b i j - |g i - g j|) := by
  have ha := u.nonneg i j
  by_cases e : g i = g j
  · have v : |g k - (g i + g j) / 2| ≤ b i k := by
      rw [← e, show (g i + g i) / 2 = g i by ring, abs_sub_comm]
      exact hg.diff_le u i k
    rw [show g i - g j = 0 from sub_eq_zero.mpr e, abs_zero]
    linarith only [mul_le_mul_of_nonneg_left v ha]
  · have v := nonconstant_base hg eq e
    have h₁ := mul_le_mul_of_nonneg_left v ha
    have h₂ := mul_nonneg (sub_nonneg.mpr hac) (sub_nonneg.mpr (hg.diff_le u i j))
    linarith only [h₁, h₂]

/-- Polynomial certificate for the squared gradient. The nonnegative slack
in the one-variable step is exactly 4 U (a - U). -/
theorem gradient_certificate {a c U V : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (hU : 0 ≤ U) (hUa : U ≤ a) (hV : 0 ≤ V)
    (h : 2 * a * V ≤ c * (2 * a - U)) :
    3 * (altSq a c * U ^ 2 + a ^ 2 * V ^ 2) ≤ 4 * a ^ 2 * altSq a c := by
  have h0 : 0 ≤ 2 * a * V := mul_nonneg (mul_nonneg (by norm_num) ha.le) hV
  have hsq := (sq_le_sq₀ h0 (h0.trans h)).mpr h
  have hs := mul_le_mul_of_nonneg_right (altitude_lower ha hac) (sq_nonneg (2 * a - U))
  have hv : 3 * a ^ 2 * V ^ 2 ≤ altSq a c * (2 * a - U) ^ 2 := by
    linarith only [hsq, hs]
  have ht := mul_nonneg (altitude_pos ha hac).le
    (mul_nonneg hU (sub_nonneg.mpr hUa))
  linarith only [hv, ht]

theorem compatible_certificate (u : PositiveUltra b) (hg : Compatible b g)
    (ha : 0 < b i j) (hac : b i j ≤ b i k) (eq : b j k = b i k) :
    3 * (altSq (b i j) (b i k) * (g j - g i) ^ 2 +
      (b i j) ^ 2 * (g k - (g i + g j) / 2) ^ 2) ≤
      4 * (b i j) ^ 2 * altSq (b i j) (b i k) := by
  have h := gradient_certificate ha hac (abs_nonneg _) (hg.diff_le u i j) (abs_nonneg _)
    (scaled_increment u hg hac eq)
  rw [sq_abs, sq_abs, sub_sq_comm (g i) (g j)] at h
  exact h

/-- The manuscript's squared-gradient formula, with its literal denominators. -/
theorem gradient_bound (u : PositiveUltra b) (hg : Compatible b g)
    (ha : 0 < b i j) (hac : b i j ≤ b i k) (eq : b j k = b i k) :
    |g i - g j| ^ 2 / (b i j) ^ 2 +
    |g k - (g i + g j) / 2| ^ 2 / ((b i k) ^ 2 - (b i j) ^ 2 / 4) ≤ (4 / 3 : ℝ) := by
  have h₁ := sq_pos_of_pos ha
  have h₂ := altitude_pos ha hac
  change _ + _ / altSq (b i j) (b i k) ≤ (4 / 3 : ℝ)
  rw [sq_abs, sq_abs, sub_sq_comm (g i) (g j),
    div_add_div _ _ h₁.ne' h₂.ne',
    div_le_div_iff₀ (mul_pos h₁ h₂) (by norm_num : (0:ℝ) < 3)]
  linarith only [compatible_certificate u hg ha hac eq]

/-- Weighted Cauchy inequality in an orthogonal frame. X is the change in
the base coordinate including the midpoint correction. Y is the change in
the coefficient of the apex. -/
theorem displacement_bound {A H p q : ℝ} (hA : 0 < A) (hH : 0 < H)
    (h : 3 * (H * p ^ 2 + A * q ^ 2) ≤ 4 * A * H) (X Y : ℝ) :
    3 * (p * X + q * Y) ^ 2 ≤ 4 * (A * X ^ 2 + H * Y ^ 2) := by
  have hn := add_nonneg (mul_nonneg hA.le (sq_nonneg X)) (mul_nonneg hH.le (sq_nonneg Y))
  apply le_of_mul_le_mul_left _ (mul_pos hA hH)
  linarith only [mul_le_mul_of_nonneg_right h hn, sq_nonneg (H * p * Y - A * q * X)]

end Tight
end UltrametricPotentials
