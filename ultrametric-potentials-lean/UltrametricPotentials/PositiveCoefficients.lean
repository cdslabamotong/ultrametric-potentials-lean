import GoodMinimum

/-!
# Draft 7, Section 6.1. Strictly positive coefficient vectors

The inner product uses each unordered pair of corner occurrences exactly
once, including when the two labels happen to coincide. Only the entries
on this finite index set matter in the table used by the selection theorem.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset Filter Topology
open scoped Classical

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {X : Model n}
  {w cap : Moments.Table} {z : Presentation n}

abbrev PairVector (n : ℕ) := ↥(pairs n) → ℝ

def coefficientTable (a : PairVector n) : Moments.Table :=
  fun i j => if h : (i,j) ∈ pairs n then a ⟨(i,j),h⟩ else 0

theorem coefficient_entry (a : PairVector n) (e : ↥(pairs n)) :
    coefficientTable a e.val.1 e.val.2 = a e := by
  unfold coefficientTable
  rw [dif_pos e.property]

theorem positive_coefficients {a : PairVector n} (ha : ∀ e, 0 < a e) :
    PositiveWeights n (coefficientTable a) := by
  intro i j lt le
  let e : ↥(pairs n) := ⟨(i,j), mem_pairs.mpr ⟨lt,le⟩⟩
  exact (ha e).trans_eq (coefficient_entry a e).symm

theorem objective_dot (a : PairVector n) (z : Presentation n) :
    objective n (coefficientTable a) (table z) = dotProduct a (squares z) := by
  unfold objective dotProduct
  rw [← sum_attach (pairs n) (fun e => coefficientTable a e.1 e.2 * table z e.1 e.2 ^ 2),
    univ_eq_attach]
  apply sum_congr rfl
  intro e _
  rw [coefficient_entry]
  rfl

/-- This minimum is over the whole admissible family, even for competitors
that have no given coordinate map or normalization. -/
theorem winner_dot_le {a : PairVector n}
    (h : Winner (occurrenceCosts D lab) cap (coefficientTable a) z)
    (ok : Admissible T (occurrenceCosts D lab) cap p) :
    dotProduct a (squares z) ≤ dotProduct a (squares (T,p)) := by
  rw [← objective_dot, ← objective_dot]
  exact (h.compare ok).1

/-- Task B in the manuscript's vector form. Return both the actual
good disk and its global minimum property. -/
theorem task_B_vector
    (lower : ∀ x y, costs D lab x y ≤ cornerDist X.pattern.faces n X.p x.val y.val)
    (ih : SmallerCoordinates n D) (a : PairVector n) (ha : ∀ e, 0 < a e) :
    ∃ z ∈ goodFamily D lab (inputCaps X) (inputSides X D lab),
      IsMinOn (fun y => dotProduct a (squares y))
        (family n (occurrenceCosts D lab) (inputCaps X)) z ∧
      dotProduct a (squares z) ≤ dotProduct a (squares (X.pattern,X.p)) := by
  obtain ⟨z,h,hg⟩ := task_B_good_minimizer lower ih (positive_coefficients ha)
  exact ⟨z,⟨h.1,hg⟩,isMinOn_iff.mpr (fun y hy => winner_dot_le h hy.2),
    winner_dot_le h (input_admissible lower)⟩

/-- The exact positive-weight inequality needed just before separation. -/
theorem good_support_positive
    (lower : ∀ x y, costs D lab x y ≤ cornerDist X.pattern.faces n X.p x.val y.val)
    (ih : SmallerCoordinates n D) (a : PairVector n) (ha : ∀ e, 0 < a e) :
    ∃ b ∈ goodSquares X D lab, IsMinOn (dotProduct a) (goodSquares X D lab) b ∧
      dotProduct a b ≤ dotProduct a (squares (X.pattern,X.p)) := by
  obtain ⟨z,hz,best,le⟩ := task_B_vector lower ih a ha
  refine ⟨squares z,⟨z,hz,rfl⟩,isMinOn_iff.mpr ?_,le⟩
  rintro _ ⟨y,hy,rfl⟩
  exact isMinOn_iff.mp best y hy.1

end UltrametricPotentials.Moments.Flip
