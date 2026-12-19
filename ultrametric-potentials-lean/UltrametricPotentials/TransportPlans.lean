import Mathlib.Analysis.Convex.Basic
import SimplexCompact
import TriangleGradient

/-! Section 2.1. The feasible matrices and the attained finite transport minimum. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Transport
open Finset
open Moments.Flip

variable {n : ℕ} {μ ν : Weights n} {p : Table n}

/-- Use exactly the coordinate simplex from the compactness argument. -/
abbrev Probability (μ : Weights n) : Prop := μ ∈ MassVector.coordinates n

def plans (μ ν : Weights n) : Set (Table n) :=
  {p | (∀ i j, 0 ≤ p i j) ∧ (∀ i, ∑ j, p i j = μ i) ∧ (∀ j, ∑ i, p i j = ν j)}

def cost (b p : Table n) : ℝ := ∑ i, ∑ j, b i j * p i j

/-- Used on probabilities. The theorem W1_minimum identifies the infimum as a minimum. -/
def W1 (b : Table n) (μ ν : Weights n) : ℝ := sInf (cost b '' plans μ ν)

theorem independent (hμ : Probability μ) (hν : Probability ν) :
    (fun i j => μ i * ν j) ∈ plans μ ν := by
  refine ⟨fun i j => mul_nonneg (hμ.1 i) (hν.1 j), fun i => ?_, fun j => ?_⟩
  · rw [← mul_sum, hν.2, mul_one]
  · rw [← sum_mul, hμ.2, one_mul]

theorem plans_nonempty (hμ : Probability μ) (hν : Probability ν) :
    (plans μ ν).Nonempty := ⟨_, independent hμ hν⟩

theorem le_row (hp : p ∈ plans μ ν) (i j : Fin n) : p i j ≤ μ i :=
  (single_le_sum (f := p i) (fun k _ => hp.1 i k) (mem_univ j)).trans_eq (hp.2.1 i)

theorem le_column (hp : p ∈ plans μ ν) (i j : Fin n) : p i j ≤ ν j :=
  (single_le_sum (f := fun k => p k j) (fun k _ => hp.1 k j) (mem_univ i)).trans_eq
    (hp.2.2 j)

theorem plans_closed (μ ν : Weights n) : IsClosed (plans μ ν) := by
  have ev (i j : Fin n) : Continuous (fun p : Table n => p i j) :=
    (continuous_apply j).comp (continuous_apply i)
  unfold plans
  simp only [Set.setOf_and, Set.setOf_forall]
  exact (isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_le continuous_const (ev i j)).inter
    ((isClosed_iInter fun i => isClosed_eq
      (continuous_finset_sum univ fun j _ => ev i j) continuous_const).inter
     (isClosed_iInter fun j => isClosed_eq
      (continuous_finset_sum univ fun i _ => ev i j) continuous_const))

theorem plans_compact (μ ν : Weights n) : IsCompact (plans μ ν) := by
  have box : IsCompact {p : Table n | ∀ i, p i ∈ {v : Weights n | ∀ j,
      v j ∈ Set.Icc 0 (μ i)}} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc
  apply box.of_isClosed_subset (plans_closed μ ν)
  exact fun _ hp i j => ⟨hp.1 i j, le_row hp i j⟩

theorem plans_convex (μ ν : Weights n) : Convex ℝ (plans μ ν) := by
  intro p hp q hq s t hs ht h
  simp only [plans, Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun i j => add_nonneg (mul_nonneg hs (hp.1 i j)) (mul_nonneg ht (hq.1 i j)),
    fun i => ?_, fun j => ?_⟩
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp.2.1, hq.2.1, ← add_mul, h, one_mul]
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp.2.2, hq.2.2, ← add_mul, h, one_mul]

theorem cost_continuous (b : Table n) : Continuous (cost b) :=
  continuous_finset_sum univ fun i _ => continuous_finset_sum univ fun j _ =>
    continuous_const.mul ((continuous_apply j).comp (continuous_apply i))

theorem W1_minimum (b : Table n) (hμ : Probability μ) (hν : Probability ν) :
    IsLeast (cost b '' plans μ ν) (W1 b μ ν) := by
  obtain ⟨p, hp, h⟩ := (plans_compact μ ν).exists_isMinOn (plans_nonempty hμ hν)
    (cost_continuous b).continuousOn
  have least : IsLeast (cost b '' plans μ ν) (cost b p) := by
    refine ⟨⟨p, hp, rfl⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact h hq
  rw [W1, least.csInf_eq]
  exact least

theorem W1_attained (b : Table n) (hμ : Probability μ) (hν : Probability ν) :
    ∃ p ∈ plans μ ν, cost b p = W1 b μ ν := (W1_minimum b hμ hν).1

theorem W1_le_cost (b : Table n) (hμ : Probability μ) (hν : Probability ν)
    (hp : p ∈ plans μ ν) : W1 b μ ν ≤ cost b p :=
  (W1_minimum b hμ hν).2 ⟨p, hp, rfl⟩

theorem W1_le_iff (b : Table n) (hμ : Probability μ) (hν : Probability ν) (r : ℝ) :
    W1 b μ ν ≤ r ↔ ∃ p ∈ plans μ ν, cost b p ≤ r := by
  constructor
  · intro h
    obtain ⟨p, hp, he⟩ := W1_attained b hμ hν
    exact ⟨p, hp, he.trans_le h⟩
  · rintro ⟨p, hp, hc⟩
    exact (W1_le_cost b hμ hν hp).trans hc

end UltrametricPotentials.Transport
