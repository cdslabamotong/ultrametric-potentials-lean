import GoodHull

/-!
# Draft 7, Section 6.1. Simultaneous domination for every corner pair

The order of the quantifiers gives one collection of disks and positive
weights for all pairs. The cap handles boundary pairs separately. The
closing pair (0,n) occurs in the cap table as an increasing pair.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset Filter Topology
open scoped Classical Pointwise

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {X : Model n}
  {z : Presentation n}

variable {m : ℕ} {Z : Fin m → Presentation n} {w : Fin m → ℝ}

theorem table_nonneg (z : Presentation n) (hi : i ≤ n) (hj : j ≤ n) :
    0 ≤ table z i j :=
  z.1.boundary.nonneg z.2 (z.1.boundary.vertex hi) (z.1.boundary.vertex hj)

theorem table_symm (z : Presentation n) (i j : ℕ) : table z i j = table z j i :=
  travel_symm _ _ _ _

theorem table_zero (z : Presentation n) (i : ℕ) : table z i i = 0 :=
  travel_self _ _ _

theorem average_side
    (hz : ∀ k, Z k ∈ family n (occurrenceCosts D lab) (inputCaps X))
    (pos : ∀ k, 0 < w k) (one : ∑ k, w k = 1)
    (lt : i < j) (le : j ≤ n) (side : IsSide n i j) :
    ∑ k, w k * table (Z k) i j ^ 2 ≤ inputCaps X i j ^ 2 := by
  calc
    _ ≤ ∑ k, w k * inputCaps X i j ^ 2 := by
      apply sum_le_sum
      intro k _
      have bound : table (Z k) i j ≤ inputCaps X i j := ((hz k).2.2 i j lt le).2 side
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (table_nonneg (Z k) (lt.le.trans le) le) bound 2) (pos k).le
    _ = _ := by rw [← sum_mul,one,one_mul]

theorem average_all_pairs
    (hz : ∀ k, Z k ∈ family n (occurrenceCosts D lab) (inputCaps X))
    (pos : ∀ k, 0 < w k) (one : ∑ k, w k = 1)
    (diag : ∀ i j, (i,j) ∈ diagonals n →
      ∑ k, w k * table (Z k) i j ^ 2 ≤ inputCaps X i j ^ 2) :
    ∀ i ≤ n, ∀ j ≤ n, ∑ k, w k * table (Z k) i j ^ 2 ≤ inputCaps X i j ^ 2 := by
  have ordered (a b : ℕ) (lt : a < b) (le : b ≤ n) :
      ∑ k, w k * table (Z k) a b ^ 2 ≤ inputCaps X a b ^ 2 := by
    by_cases side : IsSide n a b
    · exact average_side hz pos one lt le side
    exact diag a b (mem_diagonals.mpr ⟨lt,le,side⟩)
  intro a ha b hb
  rcases lt_trichotomy a b with lt|eq|gt
  · exact ordered a b lt hb
  · subst b
    simp only [table_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sum_const_zero]
    exact sq_nonneg _
  calc
    _ = ∑ k, w k * table (Z k) b a ^ 2 :=
      sum_congr rfl fun k _ => by rw [table_symm (Z k) a b]
    _ ≤ inputCaps X b a ^ 2 := ordered b a gt ha
    _ = _ := by rw [inputCaps,mark_symm X hb ha]

/-- The simultaneous domination equation of Draft 7. The support bound
uses only diagonals. For N = n+1 it is 1 + N(N-3)/2. -/
theorem task_C
    (lower : ∀ x y, costs D lab x y ≤ cornerDist X.pattern.faces n X.p x.val y.val)
    (ih : SmallerCoordinates n D) :
    ∃ m : ℕ, 0 < m ∧ m ≤ (n+1)*(n-2)/2 + 1 ∧
      ∃ (Z : Fin m → Presentation n) (w : Fin m → ℝ),
        (∀ k, Z k ∈ goodFamily D lab (inputCaps X) (inputSides X D lab)) ∧
        (∀ k, 0 < w k) ∧ (∑ k, w k) = 1 ∧
        ∀ i ≤ n, ∀ j ≤ n,
          ∑ k, w k * table (Z k) i j ^ 2 ≤ cornerDist X.pattern.faces n X.p i j ^ 2 := by
  obtain ⟨m,ne,bd,Z,w,hz,pos,one,diag⟩ := diagonal_average lower ih
  rw [diagonal_card X.pattern.size] at bd
  exact ⟨m,ne,bd,Z,w,hz,pos,one,average_all_pairs (fun k => (hz k).1) pos one diag⟩

end UltrametricPotentials.Moments.Flip
