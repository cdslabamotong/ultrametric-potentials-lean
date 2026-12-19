import MinimumChecks

/-! An exact positive selected minimum, tested with arbitrary positive weights. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset Filter Topology
open scoped Classical

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {X : Model n}
  {w cap : Moments.Table} {z : Presentation n}

namespace MinimumCheck
open TraceTest

def discreteThree : LabelMetric 3 where
  table i j := if i = j then 0 else 1
  size := by decide
  ultra := by
    constructor
    · intro i
      simp
    · intro i j h
      simp [h]
    · intro i j
      simp [eq_comm]
    intro i j k
    by_cases h : i = j
    · subst j
      exact le_max_right _ _
    rw [if_neg h]
    apply le_max_of_le_left
    split <;> norm_num

def equilateral (i : ℕ) : Plane :=
  if i = 1 then (1,0) else if i = 2 then (1/2, Real.sqrt 3 / 2) else 0

theorem strict_equilateral : StrictFaces pattern.faces equilateral := by
  intro i j k ij jk m
  obtain ⟨rfl,rfl,rfl⟩ := FlatLimit.triple ij jk m
  norm_num [area,Tight.orient,equilateral]

theorem unit_sides (lt : i < j) (le : j ≤ 2) :
    cornerDist pattern.faces 2 equilateral i j = occurrenceCosts discreteThree id i j := by
  rw [side_distance _ _ lt le (SelectedTriangle.side lt le)]
  have e : occurrenceCosts discreteThree id i j = 1 :=
    if_neg (fun h => lt.ne (index_inj (lt.le.trans le) le h))
  rw [e]
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) zero_le_one).mp
  rw [Real.sq_sqrt (distSq_nonneg _ _)]
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  rcases (show (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=1 ∧ j=2) by omega)
    with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num [equilateral,distSq] <;> nlinarith

def equilateralDisk : Model 2 := ⟨pattern,equilateral,strict_equilateral⟩

theorem equilateral_winner (hw : PositiveWeights 2 w) :
    Winner (occurrenceCosts discreteThree id) (inputCaps equilateralDisk) w
      (pattern,equilateral) := by
  refine tight_winner (z:=(pattern,equilateral)) ?_ (fun _ _ => unit_sides) hw
  refine ⟨⟨by simp [equilateral], fun i hi => ?_⟩,strict_equilateral.weak,?_⟩
  · simp [equilateral,show i ≠ 1 by omega, hi.ne']
  intro i j lt le
  exact ⟨(unit_sides lt le).symm.le,fun _ => le_rfl⟩

theorem equilateral_coordinates :
    ∃ φ, CoordinateMap equilateralDisk discreteThree id φ :=
  SelectedTriangle.coordinates (equilateral_winner
    (w:=fun _ _ => 1) (fun _ _ _ _ => zero_lt_one)) (fun _ _ _ _ => zero_lt_one)

end MinimumCheck
end UltrametricPotentials.Moments.Flip
