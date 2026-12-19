import DiagonalCount
import OrthantSeparation

/-!
# Section 6.1. Apply separation to the exact set of good vectors

First separate in all pair coordinates. Then apply Carathéodory to
the projection onto the diagonals. For every point of the projected
set choose a disk in the original good family, with all input traces.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset Filter Topology
open scoped Classical Pointwise

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {X : Model n}
  {z : Presentation n}

theorem good_upper_closed (X : Model n) (D : LabelMetric q) (lab : Fin (n+1) → Fin q) :
    IsClosed (Averaging.upper (convexHull ℝ (goodSquares X D lab))) ∧
      Convex ℝ (Averaging.upper (convexHull ℝ (goodSquares X D lab))) :=
  ⟨Averaging.upper_closed (Averaging.hull_compact (task_A4 X D lab)),
    Averaging.upper_convex (convex_convexHull ℝ _)⟩

/-- Precisely the membership claim in the manuscript, with the input
taken at its original placement. -/
theorem good_hull_membership
    (lower : ∀ x y, costs D lab x y ≤ cornerDist X.pattern.faces n X.p x.val y.val)
    (ih : SmallerCoordinates n D) :
    squares (X.pattern,X.p) ∈ convexHull ℝ (goodSquares X D lab) + Set.Ici 0 := by
  apply Averaging.support_implies_membership (task_A4 X D lab)
  intro a nn
  obtain ⟨b,hb,_,le⟩ := good_support_nonneg lower ih a nn
  exact ⟨b,hb,le⟩

def diagonalPair (e : ↥(diagonals n)) : ↥(pairs n) :=
  ⟨e.val,(mem_filter.mp e.property).1⟩

def restrictDiagonals (n : ℕ) : PairVector n →ₗ[ℝ] (↥(diagonals n) → ℝ) where
  toFun v := fun e => v (diagonalPair e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Carathéodory is applied after projection. This choice reduces the
bound by exactly the number of sides. -/
theorem diagonal_average
    (lower : ∀ x y, costs D lab x y ≤ cornerDist X.pattern.faces n X.p x.val y.val)
    (ih : SmallerCoordinates n D) :
    ∃ m : ℕ, 0 < m ∧ m ≤ (diagonals n).card + 1 ∧
      ∃ (Z : Fin m → Presentation n) (w : Fin m → ℝ),
        (∀ k, Z k ∈ goodFamily D lab (inputCaps X) (inputSides X D lab)) ∧
        (∀ k, 0 < w k) ∧ (∑ k, w k) = 1 ∧
        ∀ i j, (i,j) ∈ diagonals n →
          ∑ k, w k * table (Z k) i j ^ 2 ≤ inputCaps X i j ^ 2 := by
  obtain ⟨b,hb,le⟩ := Averaging.mem_upper.mp (good_hull_membership lower ih)
  have h : restrictDiagonals n b ∈
      convexHull ℝ (restrictDiagonals n '' goodSquares X D lab) := by
    rw [← LinearMap.image_convexHull]
    exact ⟨b,hb,rfl⟩
  obtain ⟨m,pos,bound,u,w,hu,hw,one,eq⟩ := Averaging.positive_representation h
  have realize (k : Fin m) : ∃ z ∈ goodFamily D lab (inputCaps X) (inputSides X D lab),
      restrictDiagonals n (squares z) = u k := by
    obtain ⟨_,⟨z,hz,rfl⟩,e⟩ := hu k
    exact ⟨z,hz,e⟩
  choose Z hZ eZ using realize
  rw [Fintype.card_coe] at bound
  refine ⟨m,pos,bound,Z,w,hZ,hw,one,?_⟩
  intro i j hij
  let e : ↥(diagonals n) := ⟨(i,j),hij⟩
  have coord := congrFun eq e
  rw [sum_apply] at coord
  simp only [Pi.smul_apply,smul_eq_mul,← eZ] at coord
  exact coord.trans_le (le (diagonalPair e))

end UltrametricPotentials.Moments.Flip
