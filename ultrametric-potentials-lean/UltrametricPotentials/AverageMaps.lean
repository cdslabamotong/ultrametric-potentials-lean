import DiskAverages

/-!
# Data for the weighted product in Section 6.2

Choose the actual quotient map of each factor. The corner tuple bound
uses the explicit weighted square-root expression. This module proves
neither a CAT comparison nor an extension into the product.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset Filter Topology
open scoped Classical Pointwise

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {X : Model n}
  {z : Presentation n}

/-- A single family, with one probability map per disk and all cuts
tested against that same map. -/
structure DiskAverage (X : Model n) (D : LabelMetric q) (lab : Fin (n+1) → Fin q) where
  count : ℕ
  nonempty : 0 < count
  bound : count ≤ (n+1)*(n-2)/2 + 1
  disk : Fin count → Presentation n
  weight : Fin count → ℝ
  positive : ∀ k, 0 < weight k
  total : ∑ k, weight k = 1
  feasible : ∀ k, disk k ∈ family n (occurrenceCosts D lab) (inputCaps X)
  coordinates : ∀ k, (disk k).1.boundary.Space (disk k).2 → Weights q
  valid : ∀ k, QuotientWeights (disk k).1 D lab (inputSides X D lab) (disk k).2 (coordinates k)
  domination : ∀ i ≤ n, ∀ j ≤ n,
    ∑ k, weight k * table (disk k) i j ^ 2 ≤ inputCaps X i j ^ 2

theorem task_C_with_maps
    (lower : ∀ x y, costs D lab x y ≤ cornerDist X.pattern.faces n X.p x.val y.val)
    (ih : SmallerCoordinates n D) :
    Nonempty (DiskAverage X D lab) := by
  obtain ⟨m,ne,bd,Z,w,hz,pos,one,dom⟩ := task_C lower ih
  have maps (k : Fin m) : ∃ f,
      QuotientWeights (Z k).1 D lab (inputSides X D lab) (Z k).2 f := (hz k).2
  choose f hf using maps
  exact ⟨⟨m,ne,bd,Z,w,pos,one,fun k => (hz k).1,f,hf,dom⟩⟩

namespace DiskAverage
variable (A : DiskAverage X D lab)

theorem good (k : Fin A.count) :
    A.disk k ∈ goodFamily D lab (inputCaps X) (inputSides X D lab) :=
  ⟨A.feasible k,A.coordinates k,A.valid k⟩

theorem exact_side (h : (i,j) ∈ inputSides X D lab) (k : Fin A.count) :
    table (A.disk k) i j = inputCaps X i j :=
  (inputSides_tight (A.feasible k).2 h).trans h.2.symm

theorem side_sum (h : (i,j) ∈ inputSides X D lab) :
    ∑ k, A.weight k * table (A.disk k) i j ^ 2 = inputCaps X i j ^ 2 := by
  simp only [A.exact_side h, ← sum_mul, A.total, one_mul]

theorem trace (h : (i,j) ∈ inputSides X D lab) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (k : Fin A.count) :
    A.coordinates k (projection (A.disk k).1.boundary (A.disk k).2 (edgePoint i j t)) =
      lineWeights (lab (index n i)) (lab (index n j)) t :=
  (A.valid k).trace i j h.1 h t ht

abbrev Tuple := ∀ k, (A.disk k).1.boundary.Space (A.disk k).2

def tupleCorner (i : ℕ) : A.Tuple := fun k => Realize.vertex (A.disk k) i

def weightedDist (x y : A.Tuple) : ℝ :=
  Real.sqrt (∑ k, A.weight k * dist (x k) (y k) ^ 2)

theorem corner_formula (hi : i ≤ n) (hj : j ≤ n) :
    A.weightedDist (A.tupleCorner i) (A.tupleCorner j) =
      Real.sqrt (∑ k, A.weight k * table (A.disk k) i j ^ 2) := by
  unfold weightedDist tupleCorner
  apply congrArg Real.sqrt
  apply sum_congr rfl
  intro k _
  rw [Realize.vertex,Realize.vertex,projected_corner _ _ hi hj]
  rfl

theorem corners_short (hi : i ≤ n) (hj : j ≤ n) :
    A.weightedDist (A.tupleCorner i) (A.tupleCorner j) ≤ dist (X.mark i) (X.mark j) := by
  rw [A.corner_formula hi hj]
  apply Real.sqrt_le_iff.mpr
  rw [X.dist_mark hi hj]
  exact ⟨table_nonneg (X.pattern,X.p) hi hj,A.domination i hi j hj⟩

theorem corners_tight (h : (i,j) ∈ inputSides X D lab) :
    A.weightedDist (A.tupleCorner i) (A.tupleCorner j) = dist (X.mark i) (X.mark j) := by
  obtain ⟨hi,hj,_⟩ := rim_incidence X.pattern h.1
  rw [A.corner_formula hi hj,A.side_sum h,X.dist_mark hi hj]
  exact Real.sqrt_sq (table_nonneg (X.pattern,X.p) hi hj)

end DiskAverage
end UltrametricPotentials.Moments.Flip
