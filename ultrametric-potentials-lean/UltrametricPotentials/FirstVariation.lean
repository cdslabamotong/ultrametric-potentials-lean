import RoutedStress

/-!
# From the vanishing linear form to equation (5.3)

The ordered sum counts each unordered pair twice. This accounts for
the factor two in the differential of squared length. The first
variation is an algebraic hypothesis, independent of how it was obtained.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments
open Finset
variable {n : ℕ} {p : ℕ → Plane} {σ : Table}

def firstVariation (p : ℕ → Plane) (n : ℕ) (σ : Table) (u : ℕ → Plane) : ℝ :=
  ∑ i ∈ vertices n, ∑ j ∈ vertices n,
    σ i j * (((p j).1 - (p i).1) * ((u j).1 - (u i).1) +
             ((p j).2 - (p i).2) * ((u j).2 - (u i).2))

def Stationary (p : ℕ → Plane) (n : ℕ) (σ : Table) : Prop :=
  ∀ u, firstVariation p n σ u = 0

def workAt (p : ℕ → Plane) (σ : Table) (u : ℕ → Plane) (i j : ℕ) : ℝ :=
  σ i j * (((p j).1 - (p i).1) * (u i).1 + ((p j).2 - (p i).2) * (u i).2)

theorem variation_eq (symm : ∀ i ≤ n, ∀ j ≤ n, σ i j = σ j i) (u : ℕ → Plane) :
    firstVariation p n σ u =
      -2 * (∑ i ∈ vertices n, ∑ j ∈ vertices n, workAt p σ u i j) := by
  let V := vertices n
  calc
    _ = ∑ i ∈ V, ∑ j ∈ V, -(workAt p σ u i j + workAt p σ u j i) := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      unfold workAt
      rw [symm i (mem_vertices.mp hi) j (mem_vertices.mp hj)]
      ring
    _ = -((∑ i ∈ V, ∑ j ∈ V, workAt p σ u i j) +
          (∑ i ∈ V, ∑ j ∈ V, workAt p σ u j i)) := by
      simp only [sum_neg_distrib,sum_add_distrib]
    _ = _ := by
      rw [show (∑ i ∈ V, ∑ j ∈ V, workAt p σ u j i) =
        (∑ i ∈ V, ∑ j ∈ V, workAt p σ u i j) from sum_comm]
      unfold V
      ring

theorem Stationary.test (h : Stationary p n σ)
    (symm : ∀ i ≤ n, ∀ j ≤ n, σ i j = σ j i)
    (a : ℕ) (ha : a ≤ n) (x y : ℝ) :
    ∑ j ∈ vertices n, σ a j * (((p j).1-(p a).1)*x + ((p j).2-(p a).2)*y) = 0 := by
  let u : ℕ → Plane := fun i => if i = a then (x,y) else (0,0)
  have z := h u
  rw [variation_eq symm u] at z
  have e := (mul_eq_zero.mp z).resolve_left (by norm_num)
  rw [sum_eq_single_of_mem a (mem_vertices.mpr ha)] at e
  · simpa only [workAt,u,if_true] using e
  · intro i _ ne
    simp [workAt,u,ne]

theorem Stationary.equilibrium (h : Stationary p n σ)
    (symm : ∀ i ≤ n, ∀ j ≤ n, σ i j = σ j i) : Equilibrium p n σ := by
  refine ⟨symm,?_,?_⟩
  · intro a ha
    simpa only [mul_one,mul_zero,add_zero] using h.test symm a ha 1 0
  · intro a ha
    simpa only [mul_one,mul_zero,zero_add] using h.test symm a ha 0 1

end UltrametricPotentials.Moments
