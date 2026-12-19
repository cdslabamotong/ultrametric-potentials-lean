import FanCoordinates

/-!
# The weighted Cauchy inequality on the ordered fan

For each real slope b, subtract a linear function of this slope from
the accumulated energy. The resulting potential increases by a square
divided by the positive mesh length. This also proves the equality case.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments
open Finset
variable {t u : FieldValues} {n i j : ℕ}

/-- Only differences starting at index 1 will be used. The additive
constant is fixed by summing from 0, with total division in Lean. -/
def pathEnergy (t u : FieldValues) (i : ℕ) : ℝ :=
  ∑ k ∈ range i, (u (k+1)-u k)^2 / (t (k+1)-t k)

def defect (t u : FieldValues) (i j : ℕ) : ℝ :=
  (t j-t i) * (pathEnergy t u j-pathEnergy t u i) - (u j-u i)^2

def potential (t u : FieldValues) (b : ℝ) (i : ℕ) :=
  pathEnergy t u i - 2*b*u i + b^2*t i

theorem energy_step (t u : FieldValues) (i : ℕ) :
    pathEnergy t u (i+1) - pathEnergy t u i = (u (i+1)-u i)^2 / (t (i+1)-t i) := by
  unfold pathEnergy
  rw [sum_range_succ,add_sub_cancel_left]

theorem defect_next (h : t i < t (i+1)) (u : FieldValues) :
    defect t u i (i+1) = 0 := by
  rw [defect,energy_step,mul_div_cancel₀ _ (sub_pos.mpr h).ne',sub_self]

theorem complete_square (t u : FieldValues) (b : ℝ) (i j : ℕ) :
    defect t u i j + ((u j-u i) - b*(t j-t i))^2 =
      (t j-t i)*(potential t u b j-potential t u b i) := by
  unfold defect potential
  ring

theorem IncreasingFromOne.potential_mono (h : IncreasingFromOne n t) (u : FieldValues)
    (b : ℝ) (hi : 0 < i) (ij : i ≤ j) (jn : j ≤ n) :
    potential t u b i ≤ potential t u b j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases ij.eq_or_lt with eq|lt
    · rw [eq]
    apply (ih (by omega) (by omega)).trans
    have delta := h j (by omega) jn
    have eq := complete_square t u b j (j+1)
    rw [defect_next delta,zero_add] at eq
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
      (eq ▸ sq_nonneg ((u (j+1)-u j) - b*(t (j+1)-t j)) :
        0 ≤ (t (j+1)-t j)*(potential t u b (j+1)-potential t u b j)) (sub_pos.mpr delta))

theorem secant_identity (u : FieldValues) (lt : t i < t j) :
    let b := (u j-u i)/(t j-t i)
    defect t u i j = (t j-t i)*(potential t u b j-potential t u b i) := by
  dsimp only
  rw [← complete_square,div_mul_cancel₀ _ (sub_pos.mpr lt).ne',sub_self,
    zero_pow (by decide : 2 ≠ 0),add_zero]

theorem IncreasingFromOne.defect_nonneg (h : IncreasingFromOne n t) (u : FieldValues)
    (hi : 0 < i) (ij : i < j) (jn : j ≤ n) : 0 ≤ defect t u i j := by
  have lt := h.lt hi ij jn
  rw [secant_identity u lt]
  exact mul_nonneg (sub_nonneg.mpr lt.le) (sub_nonneg.mpr (h.potential_mono u _ hi ij.le jn))

theorem IncreasingFromOne.cauchy (h : IncreasingFromOne n t) (u : FieldValues)
    (hi : 0 < i) (ij : i < j) (jn : j ≤ n) :
    (u j-u i)^2 ≤ (t j-t i)*(pathEnergy t u j-pathEnergy t u i) :=
  sub_nonneg.mp (h.defect_nonneg u hi ij jn)

/-- Zero endpoint defect forces a common affine law on the interval. -/
theorem IncreasingFromOne.affine_of_zero (h : IncreasingFromOne n t)
    (hi : 0 < i) (ij : i < j) (jn : j ≤ n) (zero : defect t u i j = 0) :
    ∃ a b : ℝ, ∀ k, i ≤ k → k ≤ j → u k = a + b*t k := by
  have lt := h.lt hi ij jn
  let b := (u j-u i)/(t j-t i)
  have endpt : potential t u b j = potential t u b i := by
    rw [secant_identity u lt] at zero
    exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (sub_pos.mpr lt).ne')
  refine ⟨u i-b*t i,b,?_⟩
  intro k ik kj
  rcases ik.eq_or_lt with eq|less
  · subst k; ring
  have same : potential t u b k = potential t u b i :=
    le_antisymm ((h.potential_mono u b (by omega) kj jn).trans endpt.le)
      (h.potential_mono u b hi less.le (by omega))
  have e := complete_square t u b i k
  rw [same,sub_self,mul_zero] at e
  have sq : ((u k-u i) - b*(t k-t i))^2 = 0 :=
    le_antisymm (by linarith only [e,h.defect_nonneg u hi less (by omega)]) (sq_nonneg _)
  linarith only [sq_eq_zero_iff.mp sq]

end UltrametricPotentials.Moments
