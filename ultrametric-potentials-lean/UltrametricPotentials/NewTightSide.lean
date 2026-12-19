import TraceProfile
/-!
# Which side acquires a new equality?

As the height tends to zero, only side 0 to 1 is tight before the
limit. The height-zero placement also has 1 to 2 tight. Compute the
actual and the prescribed values at the midpoint of that side.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Perturb Vary Collapse Present Reduce Realize Finset Filter Topology

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {J : Set (ℕ × ℕ)}
namespace TraceTest
open FlatLimit TwoLabel

def input : Model 2 :=
  ⟨pattern, u 1, (FlatLimit.strict zero_lt_one le_rfl).2⟩

def tightAt (p : Config) : Set (ℕ × ℕ) :=
  {e | RimSide 2 e.1 e.2 ∧
    cornerDist pattern.faces 2 p e.1 e.2 = occurrenceCosts unitLabels colors e.1 e.2}

theorem input_admissible {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1) :
    u h ∈ Present.slice pattern (occurrenceCosts unitLabels colors) (inputCaps input) := by
  have a : u h ∈ Present.slice pattern lower caps := FlatLimit.feasible hh.1 hh.2
  refine ⟨a.1, a.2.1, ?_⟩
  intro i j lt hj
  obtain ⟨lo, up⟩ := a.2.2 i j lt hj
  refine ⟨le_trans ?_ lo, up⟩
  rw [lower, if_neg lt.ne]
  unfold occurrenceCosts costs
  change (if colors (index 2 i) = colors (index 2 j) then (0:ℝ) else 1) ≤ 1
  split <;> norm_num

theorem tight_positive {h : ℝ} (hh : 0 < h) : tightAt (u h) = {(0,1)} := by
  ext ⟨i,j⟩
  change (RimSide 2 i j ∧ cornerDist pattern.faces 2 (u h) i j =
    occurrenceCosts unitLabels colors i j) ↔ (i,j) = (0,1)
  constructor
  · rintro ⟨s, eq⟩
    rw [rim_distance _ _ s] at eq
    have a := length_sq (u h i) (u h j)
    rw [eq] at a
    have cases : (i=0 ∧ j=1) ∨ (i=1 ∧ j=2) ∨ (i=2 ∧ j=0) := by
      unfold RimSide at s
      omega
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · norm_num [occurrenceCosts, costs, unitLabels, colors, index, distSq, u] at a
      nlinarith
    norm_num [occurrenceCosts, costs, unitLabels, colors, index, distSq, u] at a
    nlinarith [sq_nonneg h]
  intro e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  have s : RimSide 2 0 1 := .inl ⟨rfl,by decide⟩
  refine ⟨s, ?_⟩
  rw [rim_distance _ _ s]
  norm_num [occurrenceCosts, costs, unitLabels, colors, index, length, distSq, u]

theorem input_tight : inputSides input unitLabels colors = {(0,1)} :=
  tight_positive (h:=1) zero_lt_one

theorem new_tight : (1,2) ∈ tightAt (u 0) := by
  have s : RimSide 2 1 2 := .inl ⟨rfl,le_rfl⟩
  refine ⟨s, ?_⟩
  change cornerDist pattern.faces 2 (u 0) 1 2 = occurrenceCosts unitLabels colors 1 2
  rw [rim_distance _ _ s]
  norm_num [occurrenceCosts, costs, unitLabels, colors, index, length, distSq, u]

theorem midpoint (s : RimSide 2 1 2) (ht : (1:ℝ)/2 ∈ Set.Icc 0 1) :
    (field (rimPoint pattern s ht)).weights 1 = 11/20 ∧
    (MassVector.blend (targets unitLabels colors (index 2 1))
      (targets unitLabels colors (index 2 2)) (1/2)).weights 1 = 1/2 := by
  constructor
  · unfold field vector
    rw [MassVector.blend_apply _ _ (profile_range _), horizontal_rim]
    norm_num [profile, u, MassVector.atom, UltrametricPotentials.vertex]
  rw [MassVector.blend_apply _ _ ht]
  norm_num [targets, colors, index, MassVector.atom, UltrametricPotentials.vertex]

end TraceTest
end UltrametricPotentials.Moments.Flip
