import IntrinsicMoments

/-!
# Stress coefficients from the frozen routes of Section 5.2

An unordered piece is specified by additivity of distances in either
direction and absence of an intermediate corner. On such a piece
the intrinsic length equals its developed Euclidean length.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments
open Intrinsic Finset
open scoped Classical

variable {X : Type*} [MetricSpace X] {n i j : ℕ} {C : Finset X} {v : ℕ → X}
  {F : Finset (Set X)} {D : X → Plane} {T : Triangulation (D ∘ v) n}

def RoutePiece (C : Finset X) (a b x y : X) : Prop :=
  Clear C x y ∧ x ≠ y ∧
    (dist a b = dist a x + dist x y + dist y b ∨
     dist a b = dist a y + dist y x + dist x b)

theorem RoutePiece.length {a b x y : X} (piece : RoutePiece C a b x y)
    (disk : Polygon D C F) :
    0 < dist x y ∧ distSq (D x) (D y) = dist x y ^ 2 := by
  let G := (disk.mesh.tree.piece disk.cell).toCAT
  exact ⟨dist_pos.mpr piece.2.1,piece.1.straight (disk.mesh.charts.development G)⟩

def pairs (n : ℕ) := ((vertices n) ×ˢ (vertices n)).filter (fun uv => uv.1 < uv.2)

theorem mem_pairs {z : ℕ × ℕ} : z ∈ pairs n ↔ z.1 < z.2 ∧ z.2 ≤ n := by
  simp only [pairs,mem_filter,mem_product,mem_vertices]
  omega

def coefficient (C : Finset X) (v : ℕ → X) (w : Table) (i j : ℕ) (uv : ℕ × ℕ) : ℝ :=
  if RoutePiece C (v uv.1) (v uv.2) (v i) (v j)
    then w uv.1 uv.2 * dist (v uv.1) (v uv.2) / dist (v i) (v j)
    else 0

def tau (C : Finset X) (v : ℕ → X) (n : ℕ) (w : Table) (i j : ℕ) : ℝ :=
  ∑ uv ∈ pairs n, coefficient C v w i j uv

def PositiveWeights (n : ℕ) (w : Table) : Prop := ∀ i j, i < j → j ≤ n → 0 < w i j

variable {w : Table}

theorem own_coefficient (M : Indexed D C F v T) (ij : i < j) (jn : j ≤ n)
    (clear : Clear C (v i) (v j)) :
    coefficient C v w i j (i,j) = w i j := by
  have ne : v i ≠ v j := fun h => ij.ne (M.distinct _ (ij.le.trans jn) _ jn h)
  have piece : RoutePiece C (v i) (v j) (v i) (v j) :=
    ⟨clear,ne,Or.inl (by simp)⟩
  exact (if_pos piece).trans (mul_div_cancel_right₀ _ (dist_pos.mpr ne).ne')

theorem tau_lower (M : Indexed D C F v T) (pos : PositiveWeights n w)
    (ij : i < j) (jn : j ≤ n) (clear : Clear C (v i) (v j)) :
    w i j ≤ tau C v n w i j := by
  rw [← own_coefficient (w := w) M ij jn clear]
  apply single_le_sum _ (show (i,j) ∈ pairs n from mem_pairs.mpr ⟨ij,jn⟩)
  intro uv h
  have k := mem_pairs.mp h
  unfold coefficient
  split
  · exact div_nonneg (mul_nonneg (pos _ _ k.1 k.2).le dist_nonneg) dist_nonneg
  · exact le_rfl

theorem tau_zero (h : ¬ Clear C (v i) (v j)) : tau C v n w i j = 0 := by
  apply sum_eq_zero
  intro uv _
  exact if_neg (fun e => h e.1)

/-- The coefficient of an unordered pair. Only the boundary receives
the correction from the squared side lengths. -/
def routedStress (C : Finset X) (v : ℕ → X) (n : ℕ) (w η : Table) (a b : ℕ) : ℝ :=
  let i := min a b
  let j := max a b
  tau C v n w i j - if i+1 = j ∨ (i = 0 ∧ j = n) then η i j else 0

theorem routed_symm (η : Table) (i j : ℕ) :
    routedStress C v n w η i j = routedStress C v n w η j i := by
  unfold routedStress
  rw [min_comm i j,max_comm i j]

theorem routed_law (M : Indexed D C F v T) (pos : PositiveWeights n w) (η : Table) :
    DiagonalLaw C v n (routedStress C v n w η) := by
  intro i j gap jn diag
  have ij : i < j := by omega
  have off : ¬ (i+1 = j ∨ (i = 0 ∧ j = n)) := by omega
  simp only [routedStress,min_eq_left ij.le,max_eq_right ij.le,if_neg off,sub_zero]
  exact ⟨fun h => (pos i j ij jn).trans_le (tau_lower M pos ij jn h),tau_zero⟩

end UltrametricPotentials.Moments
