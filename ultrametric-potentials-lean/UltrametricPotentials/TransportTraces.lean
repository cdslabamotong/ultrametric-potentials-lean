import TransportExcess
import TraceObstruction

/-! Probability-valued maps with the prescribed affine traces. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Transport
open Finset
variable {n : ℕ} {p : Sites n} {b : Table n} {φ : Coordinates n} {C : ℝ}

/-- No cut estimate is included among the hypotheses. -/
structure Traces (p : Sites n) (b : Table n) (φ : Coordinates n) : Prop where
  prob : ∀ x, Probability (φ x)
  at_site : ∀ i k, φ (p i) k = vertex i k
  on_segment : ∀ i j, Eligible p b i j → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ k,
    φ (interpolate (p i) (p j) t) k = (1-t)*vertex i k + t*vertex j k

theorem extension_traces (h : IsExtension p b φ) : Traces p b φ :=
  ⟨fun x => ⟨h.nonneg x, h.sum_one x⟩, h.at_site, h.on_segment⟩

def W1Extension (p : Sites n) (b : Table n) (C : ℝ) : Prop :=
  ∃ φ : Coordinates n, Traces p b φ ∧
    ∀ x y, W1 b (φ x) (φ y) ≤ C * euclidean x y

def W1Three (C : ℝ) : Prop :=
  ∀ p : Sites 3, Function.Injective p → ∀ b, IsBottleneck p b → W1Extension p b C

/-- The same quantifier order for sites and the bottleneck table as Theorem 1.1. -/
def W1Uniform (C : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p : Sites n, Function.Injective p →
    ∃ b : Table n, IsBottleneck p b ∧ W1Extension p b C

theorem uniform_three (h : W1Uniform C) : W1Three C := by
  intro p hp b hb
  obtain ⟨c, hc, he⟩ := h 3 (by decide) p hp
  rwa [hb.unique hc]

/-- The old pairwise-coupling hypothesis implies probability normalization by
coupling each point to one fixed site. The converse uses an attained minimum. -/
theorem W1Three_iff_coupled (C : ℝ) : W1Three C ↔ TraceObstruction.Coupled C := by
  constructor
  · intro h p hp b hb
    obtain ⟨φ, tr, lip⟩ := h p hp b hb
    refine ⟨φ, tr.at_site, tr.on_segment, fun x y => ?_⟩
    obtain ⟨π, hπ, hc⟩ := (W1_le_iff b (tr.prob x) (tr.prob y) _).mp (lip x y)
    exact ⟨π, hπ.1, hπ.2.1, hπ.2.2, hc⟩
  · intro h p hp b hb
    obtain ⟨φ, v, tr, cp⟩ := h p hp b hb
    have prob (x : Plane) : Probability (φ x) := by
      obtain ⟨π, pos, row, col, _⟩ := cp x (p 0)
      refine ⟨fun i => ?_, ?_⟩
      · rw [← row]
        exact sum_nonneg fun j _ => pos i j
      · simp only [← row]
        rw [sum_comm]
        simp [col, v, vertex]
    refine ⟨φ, ⟨prob, v, tr⟩, fun x y => ?_⟩
    obtain ⟨π, pos, row, col, hc⟩ := cp x y
    exact (W1_le_iff b (prob x) (prob y) _).mpr ⟨π, ⟨pos, row, col⟩, hc⟩

theorem three_lower_via_couplings (nn : 0 ≤ C) (h : W1Three C) : Real.sqrt 2 ≤ C :=
  TraceObstruction.transport_lower nn ((W1Three_iff_coupled C).mp h)

/-- Scalar data can have different extensions for different g. -/
def ScalarUniform (C : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p : Sites n, Function.Injective p →
    ∃ b : Table n, IsBottleneck p b ∧
      ∀ g : Weights n, (∀ i j, |g i - g j| ≤ b i j) →
      ∃ F : Plane → ℝ, (∀ i, F (p i) = g i) ∧
        (∀ i j, Eligible p b i j → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          F (interpolate (p i) (p j) t) = (1-t)*g i + t*g j) ∧
        ∀ x y, |F x - F y| ≤ C * euclidean x y

theorem scalar_lower (nn : 0 ≤ C) (h : ScalarUniform C) : Real.sqrt 2 ≤ C := by
  apply TraceObstruction.lower_bound nn
  intro p hp b hb
  obtain ⟨c, hc, he⟩ := h 3 (by decide) p hp
  rwa [hb.unique hc]

theorem W1Uniform.toScalarUniform (h : W1Uniform C) : ScalarUniform C := by
  intro n hn p hp
  obtain ⟨b, hb, φ, tr, lip⟩ := h n hn p hp
  refine ⟨b, hb, fun g hg => ?_⟩
  refine ⟨fun x => pairing g (φ x), fun i => ?_, fun i j el t ht ht' => ?_, fun x y => ?_⟩
  · simp [pairing, tr.at_site, vertex]
  · simp [pairing, tr.on_segment i j el t ht ht', mul_add, sum_add_distrib, vertex]
    ring
  · have h' := (pairing_le_W1 (tr.prob x) (tr.prob y) hg).trans (lip x y)
    simpa only [pairing, Pi.sub_apply, mul_sub, sum_sub_distrib] using h'

end UltrametricPotentials.Transport
