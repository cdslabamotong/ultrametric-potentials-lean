import PositiveRealization
/-! Active and visible diagonals for a selected positive presentation.
The indexing and the geometric model are constructed inside the proof. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Realize
open Intrinsic Perturb Vary Collapse Present Reduce Finset
open scoped Classical
variable {n i j k l m r a b c d : ℕ} {K H : Faces} {A B I J : Finset ℕ}
    {x y : Node} {p : Config} {T : Pattern n} {t : ℝ}

variable {z : Presentation n} {b cap w : Moments.Table}

/-- The marked points of the compactness quotient, with an irrelevant
fallback outside the finite list of corner occurrences. -/
def vertex (z : Presentation n) (i : ℕ) : z.1.boundary.Space z.2 :=
  projection z.1.boundary z.2 (corner i)

def marked (z : Presentation n) : Finset (z.1.boundary.Space z.2) :=
  (vertices n).image (vertex z)

/-- The straightness and boundary-avoidance tests refer to the original
quotient, even if the planar development overlaps. -/
def VisibleOn (z : Presentation n) (i j : ℕ) : Prop :=
  length (z.2 i) (z.2 j) = table z i j ∧
    ∀ x, Between (vertex z i) x (vertex z j) → ¬ Moments.Boundary (marked z) (vertex z) n x

theorem positive_comparisons (h : Winner b cap w z) (pos : StrictFaces z.1.faces z.2) :
    let M := Model.mk z.1 z.2 pos
    Within n b cap (corners M.mark) ∧ LocalMinimum M.dev M.faces M.mark n b cap w ∧
      Selected n b cap w (corners M.mark) (M.dev (M.mark 0)) := by
  let M := Model.mk z.1 z.2 pos
  exact h.comparisons M.indexed M.matching (fun _ hi => M.dev_mark hi)

/-- Positive weights and at least four corners force a tight diagonal.
No ultrametric condition is needed for this conclusion. -/
theorem positive_active (h : Winner b cap w z) (positive : StrictFaces z.1.faces z.2)
    (size : 3 ≤ n) (pos : PositiveWeights n w) : Active n b (table z) := by
  let M := Model.mk z.1 z.2 positive
  obtain ⟨i,j,ij,jn,off,tight⟩ := h.active M.indexed M.matching
    (fun _ hi => M.dev_mark hi) size pos
  exact ⟨i,j,ij,jn,off,(M.metric_table i (ij.le.trans jn) j jn).symm.trans tight⟩

/-- The open diagonal is disjoint from the entire intrinsic boundary. -/
theorem positive_visible (h : Winner b cap w z) (positive : StrictFaces z.1.faces z.2)
    (size : 3 ≤ n) (pos : PositiveWeights n w) (ultra : UltraBounds n b) :
    ∃ i j, i+1 < j ∧ j ≤ n ∧ (0 < i ∨ j < n) ∧ table z i j = b i j ∧
      VisibleOn z i j := by
  let M := Model.mk z.1 z.2 positive
  obtain ⟨i,j,gap,jn,off,tight,straight,clear⟩ :=
    h.visible M.indexed M.matching (fun _ hi => M.dev_mark hi) size pos ultra
  have hi : i ≤ n := by omega
  have d : dist (M.mark i) (M.mark j) = table z i j := M.dist_mark hi jn
  refine ⟨i,j,gap,jn,off,d.symm.trans tight,?_,clear⟩
  change Straight M.dev (M.mark i) (M.mark j) at straight
  rw [Straight,M.dev_mark hi,M.dev_mark jn] at straight
  rw [← d]
  change length (M.p i) (M.p j) = _
  rw [length,straight,Real.sqrt_sq dist_nonneg]

/-- Existence followed by the positive branch of the diagonal alternative.
The other branch records an actual zero-area face. -/
theorem selected_alternative (nonempty : (family n b cap).Nonempty) (size : 3 ≤ n)
    (pos : PositiveWeights n w) (ultra : UltraBounds n b) :
    ∃ z : Presentation n, Winner b cap w z ∧
      ((∃ i j k, i < j ∧ j < k ∧ {i,j,k} ∈ z.1.faces ∧ area (z.2 i) (z.2 j) (z.2 k) = 0) ∨
       (∃ i j, i+1 < j ∧ j ≤ n ∧ (0 < i ∨ j < n) ∧ table z i j = b i j ∧ VisibleOn z i j)) := by
  obtain ⟨y,h⟩ := exists_selected nonempty w
  refine ⟨y,h,?_⟩
  by_cases strict : StrictFaces y.1.faces y.2
  · exact .inr (positive_visible h strict size pos ultra)
  left
  unfold StrictFaces at strict
  push_neg at strict
  obtain ⟨i,j,k,ij,jk,m,g⟩ := strict
  exact ⟨i,j,k,ij,jk,m,le_antisymm g (h.feasible.1 i j k ij jk m)⟩

end UltrametricPotentials.Moments.Realize
