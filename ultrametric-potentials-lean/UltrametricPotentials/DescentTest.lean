import CollapsedSides
import MovingTraceTest

/-!
# Exact checks at the height-zero limit of the A2 triangle

The midpoint of the closing side and the second corner are different
abstract points. They coincide in the quotient. The map still violates
the additional affine equation on the newly tight side.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Perturb Vary Collapse Present Reduce Realize Finset Filter Topology

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {J : Set (ℕ × ℕ)}

namespace TraceTest
open FlatLimit TwoLabel

def secondCorner : Point pattern.faces := pattern.boundary.vertex (by decide : 1 ≤ 2)

def closingMid : Point pattern.faces :=
  rimPoint pattern (show RimSide 2 2 0 from .inr ⟨rfl,rfl⟩)
    (show (1:ℝ)/2 ∈ Set.Icc 0 1 by constructor <;> norm_num)

theorem different_points : secondCorner ≠ closingMid := by
  intro eq
  have h := congrArg (fun a : Point pattern.faces => a.val 1) eq
  norm_num [secondCorner, closingMid, rimPoint, Collapse.Boundary.vertex,
    edgePoint, corner] at h

theorem same_projection :
    pattern.boundary.project (u 0) secondCorner = pattern.boundary.project (u 0) closingMid := by
  have ht : (1:ℝ)/2 ∈ Set.Icc 0 1 := by constructor <;> norm_num
  have hx : secondCorner.val ∈ simplex {0,1,2} :=
    corner_mem.mpr (by decide : 1 ∈ ({0,1,2} : Finset ℕ))
  have hy : closingMid.val ∈ simplex {0,1,2} :=
    enlarge (edge_point (by decide : (2:ℕ) ≠ 0) ht) (pair_subset (by decide) (by decide))
  rw [pattern.boundary.projection_eq, same_face 2 _ _ _ (one_face pattern) hx hy]
  change length (position (u 0) 2 (corner 1)) (position (u 0) 2 (edgePoint 2 0 (1/2))) = 0
  rw [position_corner _ (by decide : 1 ≤ 2), on_edge le_rfl (by decide : 0 ≤ 2)]
  norm_num [u, point, Intrinsic.lin, length, distSq]

theorem field_at_zero :
    AbstractCoordinates pattern unitLabels colors (inputSides input unitLabels colors) (u 0) field :=
  fixed_limit.1.2

def onFlat : pattern.boundary.Space (u 0) → MassVector unitLabels :=
  field_at_zero.descend

theorem flat_coordinates :
    QuotientCoordinates pattern unitLabels colors (inputSides input unitLabels colors)
      (u 0) onFlat := field_at_zero.descends

theorem closing_value :
    onFlat (pattern.boundary.project (u 0) closingMid) = MassVector.atom unitLabels 0 := by
  rw [← same_projection]
  exact at_corner 1 (by decide)

theorem flat_midpoint :
    (onFlat (projection pattern.boundary (u 0) (edgePoint 1 2 (1/2)))).weights 1 = 11/20 ∧
    (MassVector.blend (targets unitLabels colors (index 2 1))
      (targets unitLabels colors (index 2 2)) (1/2)).weights 1 = 1/2 := by
  have s : RimSide 2 1 2 := .inl ⟨rfl, le_rfl⟩
  have ht : (1:ℝ)/2 ∈ Set.Icc 0 1 := by constructor <;> norm_num
  rw [projected _ _ (rim_in_domain pattern s ht)]
  exact midpoint s ht

/-- Requiring all newly tight sides would reject this same quotient map. -/
theorem flat_wrong_traces :
    ¬ QuotientCoordinates pattern unitLabels colors (tightAt (u 0)) (u 0) onFlat := by
  intro h
  exact moving_invalid ⟨fixed_limit.1.1, h.pullback⟩

/-- Only heights in [0,1] enter the right-hand limit. -/
def onHeight (h : ℝ) : pattern.boundary.Space (u h) → Weights 2 := by
  classical
  exact if hh : h ∈ Set.Icc (0:ℝ) 1 then (fixed_valid hh).2.toWeights.descend
    else fun _ => UltrametricPotentials.vertex 0

theorem height_project {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1) (x : Point pattern.faces) :
    onHeight h (pattern.boundary.project (u h) x) = (field x).weights := by
  rw [onHeight, dif_pos hh]
  rfl

theorem height_valid {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1) :
    QuotientWeights pattern unitLabels colors (inputSides input unitLabels colors)
      (u h) (onHeight h) := by
  rw [onHeight, dif_pos hh]
  exact (fixed_valid hh).2.toWeights.descends

/-- Instantiate the varying-domain theorem at an actual collapse. -/
theorem height_limit :
    ∃! ψ : pattern.boundary.Space (u 0) → Weights 2,
      QuotientWeights pattern unitLabels colors (inputSides input unitLabels colors) (u 0) ψ ∧
      (∀ x k, Tendsto (fun a => onHeight a (pattern.boundary.project (u a) x) k)
        (𝓝[>] (0:ℝ)) (𝓝 (ψ (pattern.boundary.project (u 0) x) k))) := by
  have hp : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (u 0)) :=
    (path_continuous.fst.tendsto 0).mono_left nhdsWithin_le_nhds
  have small : ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Set.Icc (0:ℝ) 1 := by
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one)] with a ha
    exact ⟨ha.1.le,ha.2⟩
  have hu : ∀ x k, Tendsto (fun a => onHeight a (pattern.boundary.project (u a) x) k)
      (𝓝[>] (0:ℝ)) (𝓝 ((field x).weights k)) := by
    intro x k
    apply tendsto_const_nhds.congr'
    filter_upwards [small] with a ha
    exact (congrFun (height_project ha x) k).symm
  exact (task_A3_varying (T:=pattern) (U:=onHeight) (φ:=fun x => (field x).weights)
    hp hu (small.mono fun _ ha => ⟨input_admissible ha, height_valid ha⟩)).2

end TraceTest
end UltrametricPotentials.Moments.Flip
