import TransportGap

/-! Proposition 2.4 directly from the minimum transport cost on a three-site family. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Transport
open TraceObstruction
open Network (e_nonneg e_symm)
variable {a C : ℝ} {φ : Coordinates 3}

def sample (a : ℝ) : Plane := interpolate (sites a 1) (sites a 0) a

theorem all_eligible (ha : 0 < a) (ha1 : a < 1) (i j : Fin 3) (hne : i ≠ j) :
    Eligible (sites a) (length a) i j := by
  apply (eligible_iff_length (bottleneck ha ha1)).mpr
  exact ⟨hne, congrFun (congrFun (realized ha ha1) i) j⟩

theorem sample_distance (ha : 0 < a) (ha1 : a < 1) :
    euclidean (sites a 2) (sample a) = a * Real.sqrt (2-a) := by
  have h : 0 < 2 - a := by linarith
  apply (sq_eq_sq₀ (e_nonneg _ _) (mul_nonneg ha.le (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt h.le, e_symm, (euclidean_spec _ _).2]
  norm_num [sample, sites, distSq, interpolate, show (2:Fin 3) ≠ 1 by decide,
    show (2:Fin 3) ≠ 0 by decide]
  nlinarith only [root ha ha1]

theorem sample_cost (ha : 0 < a) (ha1 : a < 1) (tr : Traces (sites a) (length a) φ) :
    W1 (length a) (φ (sites a 2)) (φ (sample a)) = a * (2-a) := by
  have w : φ (sites a 2) = vertex 2 := funext (tr.at_site 2)
  have v : φ (sample a) = mixture a :=
    funext (tr.on_segment 1 0 (all_eligible ha ha1 1 0 (by decide)) a ha.le ha1.le)
  rw [w, v, mix_cost ha ha1]

theorem sample_ratio (ha : 0 < a) (ha1 : a < 1) (tr : Traces (sites a) (length a) φ) :
    W1 (length a) (φ (sites a 2)) (φ (sample a)) / euclidean (sites a 2) (sample a) =
      Real.sqrt (2-a) := by
  have h : 0 < 2 - a := by linarith
  rw [sample_cost ha ha1 tr, sample_distance ha ha1]
  apply (div_eq_iff (mul_pos ha (Real.sqrt_pos.mpr h)).ne').mpr
  rw [mul_left_comm, ← sq, Real.sq_sqrt h.le]

theorem family_lower (ha : 0 < a) (ha1 : a < 1)
    (h : W1Extension (sites a) (length a) C) : Real.sqrt (2-a) ≤ C := by
  obtain ⟨φ, tr, lip⟩ := h
  have pos : 0 < euclidean (sites a 2) (sample a) := by
    rw [sample_distance ha ha1]
    exact mul_pos ha (Real.sqrt_pos.mpr (by linarith))
  rw [← sample_ratio ha ha1 tr]
  exact (div_le_iff₀ pos).mpr (lip _ _)

/-- No sign hypothesis on C is needed here. The example itself forces positivity. -/
theorem W1_three_lower (h : W1Three C) : Real.sqrt 2 ≤ C := by
  have bound (t : ℝ) (ht : 0 < t) (ht1 : t < 1) : Real.sqrt (2-t) ≤ C :=
    family_lower ht ht1 (h _ (inj ht ht1) _ (bottleneck ht ht1))
  have nn := (Real.sqrt_nonneg _).trans (bound (1/2) (by norm_num) (by norm_num))
  apply (Real.sqrt_le_iff).mpr
  refine ⟨nn, ?_⟩
  by_contra! low
  let t := min (1/2 : ℝ) ((2-C^2)/2)
  have ht : 0 < t := lt_min (by norm_num) (half_pos (sub_pos.mpr low))
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have sm : t ≤ (2-C^2)/2 := min_le_right _ _
  linarith only [(Real.sqrt_le_iff.mp (bound t ht ht1)).2, sm, low]

theorem W1_lower (h : W1Uniform C) : Real.sqrt 2 ≤ C := W1_three_lower (uniform_three h)

/-- Both assertions of Proposition 2.4, with arbitrary finite configurations. -/
theorem proposition_2_4 (C : ℝ) (nn : 0 ≤ C) :
    (ScalarUniform C → Real.sqrt 2 ≤ C) ∧ (W1Uniform C → Real.sqrt 2 ≤ C) :=
  ⟨scalar_lower nn, W1_lower⟩

theorem half_gap : 2 / Real.sqrt 3 < Real.sqrt (3/2) := by
  apply (sq_lt_sq₀ (div_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)).mp
  rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

theorem half_no_extension :
    ¬ W1Extension (sites (1/2)) (length (1/2)) (2 / Real.sqrt 3) := by
  intro h
  have b := family_lower (by norm_num) (by norm_num) h
  rw [show (2:ℝ) - 1/2 = 3/2 by norm_num] at b
  exact (not_le.mpr half_gap) b

end UltrametricPotentials.Transport
