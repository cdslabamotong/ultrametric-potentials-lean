import TransportObstruction

/-! Unpack the main obligations independently of the abbreviations for the maps. -/
set_option autoImplicit false
noncomputable section
open UltrametricPotentials UltrametricPotentials.Transport
open Finset

example {n : ℕ} (b : Table n) (μ ν : Weights n)
    (hm : ∀ i, 0 ≤ μ i) (sm : ∑ i, μ i = 1)
    (hn : ∀ i, 0 ≤ ν i) (sn : ∑ i, ν i = 1) :
    IsLeast ((fun p : Table n => ∑ i, ∑ j, b i j * p i j) ''
      {p | (∀ i j, 0 ≤ p i j) ∧ (∀ i, ∑ j, p i j = μ i) ∧ (∀ j, ∑ i, p i j = ν j)})
      (W1 b μ ν) :=
  W1_minimum b ⟨hm, sm⟩ ⟨hn, sn⟩

example {n : ℕ} (hn : 2 ≤ n) (p : Sites n) (hp : Function.Injective p)
    (b : Table n) (hb : IsBottleneck p b) (μ ν : Weights n)
    (hm : Probability μ) (hv : Probability ν) :
    cutNorm b (μ - ν) ≤ W1 b μ ν :=
  cutNorm_le_W1 hn (hb.toUltra hp) hm hv

example (C : ℝ)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ p : Sites n, Function.Injective p →
      ∃ b : Table n, IsBottleneck p b ∧ ∃ φ : Coordinates n,
        (∀ x k, 0 ≤ φ x k) ∧ (∀ x, ∑ k, φ x k = 1) ∧
        (∀ i k, φ (p i) k = vertex i k) ∧
        (∀ i j, Eligible p b i j → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ k,
          φ (interpolate (p i) (p j) t) k = (1-t)*vertex i k + t*vertex j k) ∧
        ∀ x y, W1 b (φ x) (φ y) ≤ C * euclidean x y) : Real.sqrt 2 ≤ C := by
  apply W1_lower
  intro n hn p hp
  obtain ⟨b, hb, φ, nn, s, v, aff, lip⟩ := h n hn p hp
  exact ⟨b, hb, φ, ⟨fun x => ⟨nn x, s x⟩, v, aff⟩, lip⟩

#check plans_compact
#check W1_minimum
#check W1_le_iff
#check WassersteinPoint.distance
#check W1_triangle
#check W1_from_vertex
#check cutNorm_le_W1
#check W1_equidistant
#check W1Three_iff_coupled
#check sample_ratio
#check proposition_2_4
#check W1_lower
#check strict_gap
#check half_values
#check half_no_extension
