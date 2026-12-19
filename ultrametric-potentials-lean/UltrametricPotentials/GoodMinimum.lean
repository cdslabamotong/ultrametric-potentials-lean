import WinnerTriangle
import ShorterDisks

/-!
# Draft 7, Section 6.1. A good selected minimum

The induction hypothesis concerns strictly smaller positive disks only.
At the original size we use selection again after a metric-preserving
route. Thus the proof also gives a map on every original selected minimum,
including one with flat faces.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset Filter Topology
open scoped Classical

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {X : Model n}
  {w cap : Moments.Table} {z : Presentation n}

/-- A solution on the actual minimizer with all its tight side traces. -/
theorem winner_solution (winner : Winner (occurrenceCosts D lab) cap w z)
    (hw : PositiveWeights n w) (ih : SmallerCoordinates n D) :
    Solution z.1 z.2 (targets D lab) (costs D lab) diskK (MassVector.affine D) := by
  obtain ⟨T,p⟩ := z
  obtain ⟨A,old⟩ := encode (index n) T.split
  have ok : Admissible T (occurrenceCosts D lab) cap p := winner.feasible
  rcases reduction_step (reference_data ok) (initial_valid old ok.1)
      (reference_map T p old) (shorter_disks old ok ih) with ⟨S,path,pos,_⟩ | solved
  · obtain ⟨H,B,new,strict,r⟩ := restore_reduced old path pos
    have best := reduced_winner winner old new r strict
    exact (route_solution_iff old new r diskK_pos.le).mpr
      (positive_winner_solution best strict hw ih)
  exact outer_to_solution old diskK_pos.le solved

theorem winner_good (winner : Winner (occurrenceCosts D lab) (inputCaps X) w z)
    (hw : PositiveWeights n w) (ih : SmallerCoordinates n D) :
    Good D lab (inputSides X D lab) z :=
  good_of_solution winner.feasible (winner_solution winner hw ih)

/-- The input competes against the normalized family even if the input
placement is unnormalized. -/
theorem input_admissible
    (lower : ∀ x y, costs D lab x y ≤ cornerDist X.pattern.faces n X.p x.val y.val) :
    Admissible X.pattern (occurrenceCosts D lab) (inputCaps X) X.p := by
  refine ⟨fun i j k ij jk m => (X.pos i j k ij jk m).le, ?_⟩
  intro i j lt le
  refine ⟨?_,fun _ => le_rfl⟩
  simpa only [occurrenceCosts,index,min_eq_left (lt.le.trans le),min_eq_left le] using
    lower (index n i) (index n j)

/-- Task B in the distance-table form. Winner includes the tie-break
and comparison to every admissible presentation, over every pattern. -/
theorem task_B_good_minimizer
    (lower : ∀ x y, costs D lab x y ≤ cornerDist X.pattern.faces n X.p x.val y.val)
    (ih : SmallerCoordinates n D) (hw : PositiveWeights n w) :
    ∃ z : Presentation n, Winner (occurrenceCosts D lab) (inputCaps X) w z ∧
      Good D lab (inputSides X D lab) z := by
  obtain ⟨z,h⟩ := exists_from_competitor (input_admissible lower) w
  exact ⟨z,h,winner_good h hw ih⟩

/-- One good minimizer suffices to preclude an empty compact vector set. -/
theorem goodSquares_nonempty
    (lower : ∀ x y, costs D lab x y ≤ cornerDist X.pattern.faces n X.p x.val y.val)
    (ih : SmallerCoordinates n D) : (goodSquares X D lab).Nonempty := by
  obtain ⟨z,h,hg⟩ := task_B_good_minimizer (w:=fun _ _ => 1) lower ih (fun _ _ _ _ => zero_lt_one)
  exact ⟨squares z, z, ⟨h.1,hg⟩, rfl⟩

end UltrametricPotentials.Moments.Flip
