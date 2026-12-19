import NonnegativeCoefficients
import NewTightSide

/-!
# Checks for Section 6.1

No smaller polygon hypothesis is needed for a triangle. The example
with labels 1,0,1 forces a flat minimum for every positive weight
vector. A second check uses a positive equilateral minimum.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset Filter Topology
open scoped Classical

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {X : Model n}
  {w cap : Moments.Table} {z : Presentation n}

theorem smaller_triangle (D : LabelMetric q) : SmallerCoordinates 2 D := by
  intro m lt M
  exact (not_lt_of_ge M.pattern.size lt).elim

theorem triangle_good_minimum {M : Model 2} {labels : Fin 3 → Fin q}
    (lower : ∀ x y, costs D labels x y ≤ cornerDist M.pattern.faces 2 M.p x.val y.val)
    (hw : PositiveWeights 2 w) :
    ∃ z : Presentation 2, Winner (occurrenceCosts D labels) (inputCaps M) w z ∧
      Good D labels (inputSides M D labels) z :=
  task_B_good_minimizer lower (smaller_triangle D) hw

namespace MinimumCheck
open TraceTest TwoLabel

theorem tight_winner {b : Moments.Table} {z : Presentation 2}
    (ok : z ∈ family 2 b cap) (tight : ∀ i j, i < j → j ≤ 2 → table z i j = b i j)
    (hw : PositiveWeights 2 w) : Winner b cap w z := by
  refine ⟨ok,?_⟩
  intro U u h
  have sq (i j : ℕ) (lt : i < j) (le : j ≤ 2) :
      table z i j ^ 2 ≤ cornerDist U.faces 2 u i j ^ 2 := by
    have nn : 0 ≤ table z i j := z.1.boundary.nonneg z.2
      (z.1.boundary.vertex (lt.le.trans le)) (z.1.boundary.vertex le)
    exact pow_le_pow_left₀ nn ((tight i j lt le).trans_le (h.2 i j lt le).1) 2
  refine ⟨?_, fun _ => sq 0 2 (by decide) le_rfl⟩
  apply sum_le_sum
  intro e he
  obtain ⟨lt,le⟩ := mem_pairs.mp he
  exact mul_le_mul_of_nonneg_left (sq _ _ lt le) (hw _ _ lt le).le

def foldPoint (i : ℕ) : Plane := if i = 1 then (1,0) else 0

theorem folded_lengths (lt : i < j) (le : j ≤ 2) :
    cornerDist pattern.faces 2 foldPoint i j = occurrenceCosts unitLabels colors i j := by
  rw [side_distance pattern _ lt le (SelectedTriangle.side lt le)]
  rcases (show (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=1 ∧ j=2) by omega)
    with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num [foldPoint, length, distSq, occurrenceCosts, costs, unitLabels, colors, index]

theorem folded_winner (hw : PositiveWeights 2 w) :
    Winner (occurrenceCosts unitLabels colors) (inputCaps input) w (pattern,foldPoint) := by
  apply tight_winner _ (fun _ _ => folded_lengths) hw
  refine ⟨⟨by simp [foldPoint], fun i hi => by simp [foldPoint,show i ≠ 1 by omega]⟩,?_,?_⟩
  · intro i j k ij jk m
    obtain ⟨rfl,rfl,rfl⟩ := FlatLimit.triple ij jk m
    norm_num [area,Tight.orient,foldPoint]
  intro i j lt le
  change occurrenceCosts unitLabels colors i j ≤ cornerDist pattern.faces 2 foldPoint i j ∧ _
  rw [folded_lengths lt le]
  exact ⟨le_rfl,fun _ => ((TraceTest.input_admissible (h:=1) ⟨zero_le_one,le_rfl⟩).2.2
    i j lt le).1⟩

theorem folded_good (hw : PositiveWeights 2 w) :
    Good unitLabels colors (inputSides input unitLabels colors) (pattern,foldPoint) ∧
    cornerDist pattern.faces 2 foldPoint 0 2 = 0 := by
  refine ⟨winner_good (folded_winner hw) hw (smaller_triangle _),?_⟩
  rw [folded_lengths (by decide : 0 < 2) le_rfl]
  exact unitLabels.ultra.diag _

/-- Even though the input is positive, no selected minimum can be positive. -/
theorem no_positive_winner {y : Presentation 2} (hw : PositiveWeights 2 w)
    (h : Winner (occurrenceCosts unitLabels colors) (inputCaps input) w y) :
    ¬ StrictFaces y.1.faces y.2 := by
  intro pos
  have e := SelectedTriangle.tight (M:=Model.mk y.1 y.2 pos) h hw (by decide : 0 < 2) le_rfl
  have bad : 0 < unitLabels.table 1 1 := e.1
  exact (lt_irrefl 0) (bad.trans_eq (unitLabels.ultra.diag _))

end MinimumCheck
end UltrametricPotentials.Moments.Flip
