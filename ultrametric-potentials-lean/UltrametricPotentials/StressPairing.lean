import RoutedStress

/-!
# Equilibrium annihilates the polarized stress form

Use the unordered pairs of Section 5.2. Each real field on the corners
is represented by a sequence, restricted to indices 0 through n.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments
open Finset
abbrev FieldValues := ℕ → ℝ

variable {p : ℕ → Plane} {n : ℕ} {σ : Table} {x y : FieldValues}

def Balanced (n : ℕ) (σ : Table) (x : FieldValues) : Prop :=
  ∀ i ≤ n, ∑ j ∈ vertices n, σ i j * (x j - x i) = 0

def pairing (n : ℕ) (σ : Table) (x y : FieldValues) : ℝ :=
  ∑ ij ∈ pairs n, σ ij.1 ij.2 * (x ij.2 - x ij.1) * (y ij.2 - y ij.1)

def stressForm (n : ℕ) (σ : Table) (z : FieldValues) : ℝ :=
  ∑ ij ∈ pairs n, σ ij.1 ij.2 * (z ij.1 - z ij.2)^2

theorem Equilibrium.first (h : Equilibrium p n σ) : Balanced n σ (fun i => (p i).1) := h.x
theorem Equilibrium.second (h : Equilibrium p n σ) : Balanced n σ (fun i => (p i).2) := h.y

theorem Balanced.linear (hx : Balanced n σ x) (hy : Balanced n σ y) (a b c : ℝ) :
    Balanced n σ (fun i => a*x i + b*y i + c) := by
  intro i hi
  calc
    _ = a * (∑ j ∈ vertices n, σ i j * (x j - x i)) +
        b * (∑ j ∈ vertices n, σ i j * (y j - y i)) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      ring
    _ = 0 := by rw [hx i hi,hy i hi]; ring

/-- Fold a zero-diagonal ordered sum along the diagonal. -/
theorem fold_pairs (n : ℕ) (f : ℕ → ℕ → ℝ) (zero : ∀ i, f i i = 0) :
    (∑ ij ∈ pairs n, (f ij.1 ij.2 + f ij.2 ij.1)) =
      ∑ i ∈ vertices n, ∑ j ∈ vertices n, f i j := by
  rw [sum_add_distrib,pairs,sum_filter,sum_filter,sum_product,sum_product]
  simp only
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with lt|eq|gt
  · rw [if_pos lt,if_neg (not_lt.mpr lt.le),add_zero]
  · subst j; simp [zero]
  · rw [if_neg (not_lt.mpr gt.le),if_pos gt,zero_add]

theorem Balanced.pairing_zero (hx : Balanced n σ x)
    (symm : ∀ i ≤ n, ∀ j ≤ n, σ i j = σ j i) (y : FieldValues) :
    pairing n σ x y = 0 := by
  let f := fun i j => σ i j * (x j - x i) * (-y i)
  calc
    _ = ∑ ij ∈ pairs n, (f ij.1 ij.2 + f ij.2 ij.1) := by
      apply sum_congr rfl
      intro ij h
      obtain ⟨lt,le⟩ := mem_pairs.mp h
      unfold f
      rw [symm _ le _ (lt.le.trans le)]
      ring
    _ = ∑ i ∈ vertices n, ∑ j ∈ vertices n, f i j := fold_pairs n f (by intro i; simp [f])
    _ = 0 := by
      apply sum_eq_zero
      intro i hi
      unfold f
      rw [← sum_mul,hx _ (mem_vertices.mp hi),zero_mul]

theorem Balanced.form_zero (hx : Balanced n σ x)
    (symm : ∀ i ≤ n, ∀ j ≤ n, σ i j = σ j i) : stressForm n σ x = 0 := by
  rw [← hx.pairing_zero symm x]
  apply sum_congr rfl
  intro ij _
  ring

end UltrametricPotentials.Moments
