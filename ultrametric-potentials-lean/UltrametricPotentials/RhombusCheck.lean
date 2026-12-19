import StressSquare
import StressVariation

/-!
# The energy comparison need not be strict

The same positive pair weights work for the square and its affine
deformation. The boundary lengths remain one, both diagonals stay
strictly longer than one, and diagonal 02 shortens at equal energy.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.SquareCheck

def rhombus (i : ℕ) : Plane :=
  ((points i).1 - (5/13)*(points i).2,(12/13)*(points i).2)

def unitWeights : Table := fun _ _ => 1

theorem rhombus_strict : StrictPolygon rhombus 3 := by
  obtain ⟨size,d,side⟩ := polygon
  refine ⟨size,d,?_⟩
  intro a ha b hb adj c hc ca cb
  have id : area (rhombus a) (rhombus b) (rhombus c) =
      (12/13) * area (points a) (points b) (points c) := by
    simp only [area,Tight.orient,rhombus]
    ring
  rw [id,← mul_assoc,mul_comm d,mul_assoc]
  exact mul_pos (by norm_num) (side _ ha _ hb adj _ hc ca cb)

theorem preserves_sides : FixedSides 3 points rhombus := by
  intro i j lt jn side
  have h : (i=0 ∧ j=1) ∨ (i=1 ∧ j=2) ∨ (i=2 ∧ j=3) ∨ (i=0 ∧ j=3) := by omega
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num [rhombus,distSq,points]

theorem same_diagonal_weights : AgreesOnDiagonals 3 weights unitWeights := by
  intro i j gap le diag
  have h : (i=0 ∧ j=2) ∨ (i=1 ∧ j=3) := by omega
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [weights,unitWeights]

theorem equal_energy :
    weightedEnergy 3 unitWeights rhombus = weightedEnergy 3 unitWeights points := by
  apply (energy_eq_iff polygon balanced diagonals preserves_sides same_diagonal_weights
    (Or.inr (by norm_num [weights]))).mpr
  constructor
  · refine ⟨0,-5/13,0,?_⟩
    intro i _
    simp only [dx,rhombus]
    ring
  · refine ⟨0,-1/13,0,?_⟩
    intro i _
    simp only [dy,rhombus]
    ring

theorem diagonal_lengths :
    distSq (points 0) (points 2) = 2 ∧ distSq (points 1) (points 3) = 2 ∧
    distSq (rhombus 0) (rhombus 2) = 16/13 ∧ distSq (rhombus 1) (rhombus 3) = 36/13 := by
  norm_num [distSq,rhombus,points]

theorem shorter_at_equal_energy :
    StrictPolygon rhombus 3 ∧ FixedSides 3 points rhombus ∧
    PositiveWeights 3 unitWeights ∧
    weightedEnergy 3 unitWeights rhombus = weightedEnergy 3 unitWeights points ∧
    distSq (rhombus 0) (rhombus 2) < distSq (points 0) (points 2) ∧
    1 < distSq (rhombus 0) (rhombus 2) ∧ 1 < distSq (rhombus 1) (rhombus 3) := by
  refine ⟨rhombus_strict,preserves_sides,fun _ _ _ _ => zero_lt_one,equal_energy,?_⟩
  obtain ⟨a,_,b,c⟩ := diagonal_lengths
  rw [a,b,c]
  norm_num

end UltrametricPotentials.Moments.SquareCheck
