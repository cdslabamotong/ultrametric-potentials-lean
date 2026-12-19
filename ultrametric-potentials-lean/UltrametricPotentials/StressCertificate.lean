import SlopeEnergy

/-!
# Exact identity for the negative of the stress form

The first coordinate removes the singular corner at index zero.
The second gives the cancellation against every test function,
including a step at any prescribed gap of the fan.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments
open Finset
variable {n : ℕ} {σ : Table} {s t : FieldValues}

/-- For i < j the only boundary pairs have j = i+1 or (i,j) = (0,n). -/
def NonnegDiagonals (n : ℕ) (σ : Table) : Prop :=
  ∀ i j, i+1 < j → j ≤ n → (0 < i ∨ j < n) → 0 ≤ σ i j

def normalized (s z : FieldValues) (i : ℕ) := (z i-z 0)/s i

def scaledWeight (σ : Table) (s : FieldValues) (i j : ℕ) :=
  σ i j * s i * s j

def loss (σ : Table) (s t u : FieldValues) (ij : ℕ × ℕ) :=
  scaledWeight σ s ij.1 ij.2 * defect t u ij.1 ij.2

namespace StressFrame
variable (h : StressFrame n σ s t)
include h

theorem recover (z : FieldValues) (i : ℕ) (hi : i ≤ n) :
    s i * normalized s z i = z i - z 0 := by
  rcases (Nat.zero_le i).eq_or_lt with eq|pos
  · subst i; rw [h.origin,zero_mul,sub_self]
  exact mul_div_cancel₀ _ (h.positive i pos hi).ne'

theorem normalization (symm : ∀ i ≤ n, ∀ j ≤ n, σ i j = σ j i) (z : FieldValues) :
    stressForm n σ z =
      ∑ ij ∈ pairs n, scaledWeight σ s ij.1 ij.2 *
        (normalized s z ij.2 - normalized s z ij.1)^2 := by
  let u := normalized s z
  have e := h.horizontal.pairing_zero symm (fun i => s i * (u i)^2)
  calc
    _ = (∑ ij ∈ pairs n, scaledWeight σ s ij.1 ij.2 * (u ij.2 - u ij.1)^2) +
        pairing n σ s (fun i => s i * (u i)^2) := by
      rw [stressForm,pairing,← sum_add_distrib]
      apply sum_congr rfl
      intro ij hij
      obtain ⟨lt,le⟩ := mem_pairs.mp hij
      have eq : z ij.1 - z ij.2 = s ij.1*u ij.1 - s ij.2*u ij.2 := by
        unfold u
        rw [h.recover z _ (lt.le.trans le),h.recover z _ le]
        ring
      rw [eq]
      unfold scaledWeight
      ring
    _ = _ := by rw [e,add_zero]

/-- All step-function cut sums follow from this one identity. -/
theorem cancellation (symm : ∀ i ≤ n, ∀ j ≤ n, σ i j = σ j i) (v : FieldValues) :
    (∑ ij ∈ pairs n, scaledWeight σ s ij.1 ij.2 *
        (t ij.2 - t ij.1) * (v ij.2 - v ij.1)) = 0 := by
  let y := fun i => s i * t i
  calc
    _ = pairing n σ y (fun i => s i*v i) - pairing n σ s (fun i => y i*v i) := by
      rw [pairing,pairing,← sum_sub_distrib]
      apply sum_congr rfl
      intro ij _
      unfold scaledWeight y
      ring
    _ = 0 := by
      unfold y
      rw [h.vertical.pairing_zero symm,h.horizontal.pairing_zero symm,sub_self]

theorem cut_sum (symm : ∀ i ≤ n, ∀ j ≤ n, σ i j = σ j i) (k : ℕ) :
    (∑ ij ∈ (pairs n).filter (fun ij => 0 < ij.1 ∧ ij.1 ≤ k ∧ k < ij.2),
      scaledWeight σ s ij.1 ij.2 * (t ij.2 - t ij.1)) = 0 := by
  let v : FieldValues := fun i => if i ≤ k then 0 else 1
  rw [← h.cancellation symm v,sum_filter]
  apply sum_congr rfl
  intro ij hij
  obtain ⟨lt,_⟩ := mem_pairs.mp hij
  rcases (Nat.zero_le ij.1).eq_or_lt with zero|pos
  · simp [← zero,scaledWeight,h.origin]
  unfold v
  split_ifs <;> first | omega | ring

theorem deficit_identity (symm : ∀ i ≤ n, ∀ j ≤ n, σ i j = σ j i) (z : FieldValues) :
    -stressForm n σ z = ∑ ij ∈ pairs n, loss σ s t (normalized s z) ij := by
  let u := normalized s z
  calc
    _ = (∑ ij ∈ pairs n, scaledWeight σ s ij.1 ij.2 *
        (t ij.2 - t ij.1) * (pathEnergy t u ij.2 - pathEnergy t u ij.1)) -
        stressForm n σ z := by rw [h.cancellation symm,zero_sub]
    _ = _ := by
      rw [h.normalization symm,← sum_sub_distrib]
      apply sum_congr rfl
      intro ij _
      unfold u loss defect
      ring

theorem loss_nonneg (diag : NonnegDiagonals n σ) (u : FieldValues)
    (ij : ℕ × ℕ) (mem : ij ∈ pairs n) : 0 ≤ loss σ s t u ij := by
  obtain ⟨lt,le⟩ := mem_pairs.mp mem
  unfold loss scaledWeight
  rcases (Nat.zero_le ij.1).eq_or_lt with zero|pos
  · rw [← zero,h.origin,mul_zero,zero_mul,zero_mul]
  by_cases edge : ij.2 = ij.1+1
  · rw [edge,defect_next (h.increasing ij.1 pos (by omega)),mul_zero]
  have a := diag ij.1 ij.2 (by omega) le (Or.inl pos)
  exact mul_nonneg (mul_nonneg (mul_nonneg a (h.positive _ pos (lt.le.trans le)).le)
    (h.positive _ (pos.trans lt) le).le) (h.increasing.defect_nonneg u pos lt le)

theorem nonpositive (symm : ∀ i ≤ n, ∀ j ≤ n, σ i j = σ j i)
    (diag : NonnegDiagonals n σ) (z : FieldValues) : stressForm n σ z ≤ 0 := by
  apply neg_nonneg.mp
  rw [h.deficit_identity symm]
  exact sum_nonneg (h.loss_nonneg diag _)

theorem zero_defect (symm : ∀ i ≤ n, ∀ j ≤ n, σ i j = σ j i)
    (diag : NonnegDiagonals n σ) {z : FieldValues} (zero : stressForm n σ z = 0)
    {i j : ℕ} (hi : 0 < i) (ij : i < j) (jn : j ≤ n) (pos : 0 < σ i j) :
    defect t (normalized s z) i j = 0 := by
  have e := h.deficit_identity symm z
  rw [zero,neg_zero] at e
  have a := (sum_eq_zero_iff_of_nonneg (h.loss_nonneg diag _)).mp e.symm (i,j)
    (mem_pairs.mpr ⟨ij,jn⟩)
  have weight : 0 < scaledWeight σ s i j :=
    mul_pos (mul_pos pos (h.positive i hi (ij.le.trans jn))) (h.positive j (hi.trans ij) jn)
  exact (mul_eq_zero.mp a).resolve_left weight.ne'

end StressFrame
end UltrametricPotentials.Moments
