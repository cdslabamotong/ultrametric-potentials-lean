import TransportGluing

/-! Metric laws for the finite transport minimum, and its value from a point mass. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Transport
open Finset Moments.Flip

variable {n : ℕ} {μ ν : Weights n} {b p : Table n}

theorem W1_nonneg (u : PositiveUltra b) (hμ : Probability μ) (hν : Probability ν) :
    0 ≤ W1 b μ ν := by
  obtain ⟨p, hp, e⟩ := W1_attained b hμ hν
  rw [← e]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (u.nonneg i j) (hp.1 i j)

theorem W1_self (u : PositiveUltra b) (hμ : Probability μ) : W1 b μ μ = 0 := by
  let p : Table n := fun i j => if i = j then μ i else 0
  have hp : p ∈ plans μ μ := by
    refine ⟨fun i j => ?_, fun i => by simp [p], fun j => by simp [p]⟩
    unfold p
    split <;> first | exact hμ.1 i | exact le_rfl
  have hc : cost b p = 0 := by simp [cost, p, u.diag]
  exact le_antisymm ((W1_le_cost b hμ hμ hp).trans_eq hc) (W1_nonneg u hμ hμ)

theorem W1_swap_le (u : PositiveUltra b) (hμ : Probability μ) (hν : Probability ν) :
    W1 b ν μ ≤ W1 b μ ν := by
  obtain ⟨p, hp, e⟩ := W1_attained b hμ hν
  have h : (fun i j => p j i) ∈ plans ν μ := ⟨fun i j => hp.1 j i, hp.2.2, hp.2.1⟩
  refine (W1_le_cost b hν hμ h).trans_eq (Eq.trans ?_ e)
  unfold cost
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [u.symm j i]

theorem W1_symm (u : PositiveUltra b) (hμ : Probability μ) (hν : Probability ν) :
    W1 b μ ν = W1 b ν μ := le_antisymm (W1_swap_le u hν hμ) (W1_swap_le u hμ hν)

theorem W1_eq_zero (u : PositiveUltra b) (hμ : Probability μ) (hν : Probability ν) :
    W1 b μ ν = 0 ↔ μ = ν := by
  constructor
  · intro h
    obtain ⟨p, hp, e⟩ := W1_attained b hμ hν
    have nn (i j : Fin n) : 0 ≤ b i j * p i j := mul_nonneg (u.nonneg i j) (hp.1 i j)
    have off (i j : Fin n) (ne : i ≠ j) : p i j = 0 := by
      have row : ∑ k, b i k * p i k = 0 :=
        (sum_eq_zero_iff_of_nonneg (fun l _ => sum_nonneg fun k _ => nn l k)).mp
          (e.trans h) i (mem_univ _)
      exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun k _ => nn i k)).mp
        row j (mem_univ _))).resolve_left (u.pos ne).ne'
    funext i
    rw [← hp.2.1 i, ← hp.2.2 i]
    apply sum_congr rfl
    intro j _
    by_cases eq : i = j
    · rw [eq]
    · rw [off i j eq, off j i (Ne.symm eq)]
  · rintro rfl
    exact W1_self u hμ

theorem vertex_probability (w : Fin n) : Probability (vertex w) := by
  exact ⟨fun k => by unfold vertex; split <;> simp, by simp [vertex]⟩

/-- Starting at a point mass forces every feasible plan to use the same row. -/
theorem W1_from_vertex (b : Table n) (w : Fin n) (hν : Probability ν) :
    W1 b (vertex w) ν = ∑ j, b w j * ν j := by
  obtain ⟨p, hp, he⟩ := W1_attained b (vertex_probability w) hν
  have off (i j : Fin n) (hi : i ≠ w) : p i j = 0 :=
    le_antisymm ((le_row hp i j).trans_eq (if_neg hi)) (hp.1 i j)
  rw [← he, cost, sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← hp.2.2 j, mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : i = w
  · rw [h]
  · simp [off i j h]

theorem W1_vertices (b : Table n) (w v : Fin n) :
    W1 b (vertex w) (vertex v) = b w v := by
  rw [W1_from_vertex b w (vertex_probability v)]
  simp [vertex]

/-- A separate type preserves the original cut metric on MassVector. -/
structure WassersteinPoint {n : ℕ} (D : LabelMetric n) where
  mass : MassVector D

namespace WassersteinPoint
variable {D : LabelMetric n}

theorem prob (x : WassersteinPoint D) : Probability x.mass.weights :=
  ⟨x.mass.nonneg, x.mass.total⟩

instance metric : MetricSpace (WassersteinPoint D) where
  dist x y := W1 D.table x.mass.weights y.mass.weights
  dist_self x := W1_self D.ultra x.prob
  dist_comm x y := W1_symm D.ultra x.prob y.prob
  dist_triangle x y z := W1_triangle D.ultra x.prob y.prob z.prob
  eq_of_dist_eq_zero := fun {x y} h => by
    have e := MassVector.ext ((W1_eq_zero D.ultra x.prob y.prob).mp h)
    cases x
    cases y
    congr

theorem distance (x y : WassersteinPoint D) :
    dist x y = W1 D.table x.mass.weights y.mass.weights := rfl

end WassersteinPoint
end UltrametricPotentials.Transport
