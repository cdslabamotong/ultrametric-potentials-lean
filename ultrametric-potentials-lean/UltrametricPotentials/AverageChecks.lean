import AverageMaps
import MinimumChecks

/-!
# Checks for the quantifiers and small cases in Section 6.1

The first example checks the abstract averaging lemma. The two vectors
are not claimed to arise from particular disks. The triangle and
quadrilateral checks use actual intrinsic presentations.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset Filter Topology
open scoped Classical Pointwise

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {X : Model n}
  {z : Presentation n}

namespace AverageCheck

def left : Fin 2 → ℝ := fun i => if i = 0 then 2 else 0
def right : Fin 2 → ℝ := fun i => if i = 0 then 0 else 2
def two : Set (Fin 2 → ℝ) := {left,right}
def target : Fin 2 → ℝ := fun _ => 1

theorem two_compact : IsCompact two :=
  ((Set.finite_singleton right).insert left).isCompact

/-- Neither individual choice is dominated. -/
theorem no_single : ¬ ∃ v ∈ two, v ≤ target := by
  rintro ⟨v,hv,h⟩
  rcases (show v = left ∨ v = right from hv) with rfl|rfl
  · have e := h 0
    norm_num [left,target] at e
  have e := h 1
  norm_num [right,target] at e

theorem two_support (a : Fin 2 → ℝ) :
    ∃ v ∈ two, dotProduct a v ≤ dotProduct a target := by
  rcases le_total (a 0) (a 1) with le | le
  · refine ⟨left,Set.mem_insert _ _,?_⟩
    norm_num [dotProduct,Fin.sum_univ_two,left,target]
    linarith
  refine ⟨right,Set.mem_insert_of_mem _ rfl,?_⟩
  norm_num [dotProduct,Fin.sum_univ_two,right,target]
  linarith

theorem half_each :
    (1/2:ℝ) • left + (1/2:ℝ) • right = target := by
  funext i
  simp only [left,right,target,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  split <;> norm_num

theorem two_simultaneous :
    ∃ m : ℕ, 0 < m ∧ m ≤ 3 ∧
      ∃ (u : Fin m → Fin 2 → ℝ) (w : Fin m → ℝ), (∀ k, u k ∈ two) ∧
        (∀ k, 0 < w k) ∧ (∑ k, w k) = 1 ∧ ∀ i, ∑ k, w k * u k i ≤ target i := by
  simpa only [Fintype.card_fin] using
    Averaging.simultaneous two_compact (x:=target) (fun a _ => two_support a)

/-- For three corners the projected space has dimension zero. -/
theorem triangle {M : Model 2} {labels : Fin 3 → Fin q}
    (lower : ∀ x y, costs D labels x y ≤ cornerDist M.pattern.faces 2 M.p x.val y.val) :
    ∃ A : DiskAverage M D labels, A.count = 1 := by
  obtain ⟨A⟩ := task_C_with_maps lower (smaller_triangle D)
  have h := A.nonempty
  have b := A.bound
  exact ⟨A,by omega⟩

theorem quadrilateral {M : Model 3} {labels : Fin 4 → Fin q}
    (lower : ∀ x y, costs D labels x y ≤ cornerDist M.pattern.faces 3 M.p x.val y.val)
    (ih : SmallerCoordinates 3 D) :
    ∃ A : DiskAverage M D labels, A.count ≤ 3 := by
  obtain ⟨A⟩ := task_C_with_maps lower ih
  exact ⟨A,A.bound⟩

/-- Instantiate the result on the previous positive, repeated-label input. -/
theorem repeated_labels :
    ∃ A : DiskAverage TraceTest.input TwoLabel.unitLabels TraceTest.colors,
      A.count = 1 ∧ A.weightedDist (A.tupleCorner 0) (A.tupleCorner 1) =
        dist (TraceTest.input.mark 0) (TraceTest.input.mark 1) := by
  have ok := (TraceTest.input_admissible (h:=1) ⟨zero_le_one,le_rfl⟩).2
  obtain ⟨A,c⟩ := triangle (M:=TraceTest.input) (admissible_costs ok)
  exact ⟨A,c,A.corners_tight (by rw [TraceTest.input_tight]; exact rfl)⟩

end AverageCheck
end UltrametricPotentials.Moments.Flip
