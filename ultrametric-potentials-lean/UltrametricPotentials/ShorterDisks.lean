import WinnerTransfer
import BinaryMaps

/-!
# Section 6.1. Only shorter lists enter the induction hypothesis

Admissibility is stored on unordered pairs. Recover the full table on
occurrences, then use the original quotient to witness all lower bounds.
The recursive call to the general reduction has size at most n - 1 in
the last-index convention. It is never applied to the whole input.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset Filter Topology
open scoped Classical

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {X : Model n}
  {w cap : Moments.Table} {z : Presentation n}

theorem admissible_costs (ok : Admissible T (occurrenceCosts D lab) cap p)
    (x y : Fin (n+1)) :
    costs D lab x y ≤ cornerDist T.faces n p x.val y.val := by
  have pair (a b : Fin (n+1)) (lt : a.val < b.val) :
      costs D lab a b ≤ cornerDist T.faces n p a.val b.val := by
    simpa only [occurrenceCosts, occurrence_index] using
      (ok.2 _ _ lt (Nat.le_of_lt_succ b.isLt)).1
  rcases lt_trichotomy x.val y.val with lt|eq|lt
  · exact pair x y lt
  · obtain rfl := Fin.ext eq
    exact le_of_eq ((D.ultra.diag _).trans (travel_self _ _ _).symm)
  exact (D.ultra.symm _ _).trans_le ((pair y x lt).trans_eq (travel_symm _ _ _ _))

theorem cost_span (D : LabelMetric q) (lab : Fin (n+1) → Fin q) (a b : Fin (n+1)) :
    dist (targets D lab a) (targets D lab b) ≤ diskK * costs D lab a b := by
  have e : dist (targets D lab a) (targets D lab b) = costs D lab a b :=
    MassVector.dist_atom _ _
  rw [← e]
  exact le_mul_of_one_le_left dist_nonneg TwoLabel.one_le_K

theorem reference_data (ok : Admissible T (occurrenceCosts D lab) cap p) :
    Data (Ref T p) (targets D lab) (costs D lab) := by
  refine data_of_bounds (admissible_costs ok) (fun _ _ => D.ultra.symm _ _)
    (fun a b c => D.ultra.tri (lab a) (lab c) (lab b)) ?_
  intro a b h
  exact dist_eq_zero.mp (le_antisymm ((cost_span D lab a b).trans
    (mul_nonpos_of_nonneg_of_nonpos diskK_pos.le h)) dist_nonneg)

/-- Renumbering may repeat symbols. The new label function uses the same
positive ultrametric on the original label set. -/
theorem smaller_metric_cases (ih : SmallerCoordinates n D) (p : Config)
    (lab : Fin (n+1) → Fin q) (size : 2 ≤ n) :
    MetricCases (n-1) (place p) (targets D lab) (costs D lab) diskK (MassVector.affine D) := by
  intro m le U ι good lower
  let M := Model.mk U (place p ∘ ι) good
  let labels : Fin (m+1) → Fin q := fun a => lab (ι a.val)
  obtain ⟨_,h⟩ := ih m (by omega) M labels (fun a b =>
    lower _ (Nat.le_of_lt_succ a.isLt) _ (Nat.le_of_lt_succ b.isLt))
  exact (solution_iff (M:=M)).mpr ⟨_, h.realizes⟩

/-- The strict inequality in Smaller pays for the one-step offset
between the face count and the final index. -/
theorem shorter_disks {A : Arm (Fin (n+1))}
    (old : Code (index n) 0 n T.faces A)
    (ok : Admissible T (occurrenceCosts D lab) cap p) (ih : SmallerCoordinates n D) :
    Smaller (place p) (Ref T p) diskK
      (TightRule (place p) (targets D lab) (costs D lab) (MassVector.affine D).test)
      (outer (index n) n A).size := by
  have data := reference_data ok
  have cases := smaller_metric_cases ih p lab T.size
  have pos : PositiveCases (n-1) (place p) (targets D lab) (costs D lab)
      diskK (MassVector.affine D) :=
    fun m le U ι good h => metric_to_chart _ (cases m le U ι good h)
  intro S lt valid witness
  apply section_5_1_reduction data valid witness
  intro U le
  apply positive_input (MassVector.affine D) data diskK_pos.le (cost_span D lab) pos
  have size := old.size
  change S.size < A.size + 0 at lt
  omega

end UltrametricPotentials.Moments.Flip
