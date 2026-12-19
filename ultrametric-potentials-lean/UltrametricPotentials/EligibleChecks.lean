import EligibleEmbedding
import Mathlib.Tactic.FinCases

/-!
# Regression theorems for the eligible graph

The tables are arbitrary subject to the actual bottleneck specification.
Existence for each placement follows from exists_bottleneck.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials
open Relation Finset
open scoped Classical

variable {n : ℕ} {p : Sites n} {b : Table n} {i j k l : Fin n}


namespace EligibleExamples
open EligibleGraph

def square : Sites 4 := fun a =>
  (if a.val = 1 ∨ a.val = 2 then 1 else 0, if a.val < 2 then 0 else 1)

theorem square_inj : Function.Injective square := by
  intro i j
  fin_cases i <;> fin_cases j <;> intro h <;>
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h <;> norm_num [square] at h₁ h₂ ⊢

theorem three : (3 : Fin 4).val = 3 := rfl

theorem sides {b : Table 4} (hb : IsBottleneck square b) :
    Eligible square b 0 1 ∧ Eligible square b 1 2 ∧
    Eligible square b 2 3 ∧ Eligible square b 3 0 := by
  refine ⟨EligibleGraph.nearest hb (by decide) ?_,EligibleGraph.nearest hb (by decide) ?_,
    EligibleGraph.nearest hb (by decide) ?_,EligibleGraph.nearest hb (by decide) ?_⟩ <;>
    intro k <;> fin_cases k <;> norm_num [distSq,square,three] <;> decide

theorem diagonals {b : Table 4} (hb : IsBottleneck square b) :
    ¬ Eligible square b 0 2 ∧ ¬ Eligible square b 1 3 := by
  constructor
  · intro e
    have h := (empty_diameter square_inj hb e) 1 (by decide) (by decide)
    norm_num [power,square,three] at h
  intro e
  have h := (empty_diameter square_inj hb e) 2 (by decide) (by decide)
  norm_num [power,square,three] at h

theorem adjacent {b : Table 4} (hb : IsBottleneck square b) :
    segment ℝ (square 0) (square 1) ∩ segment ℝ (square 1) (square 2) = {square 1} := by
  obtain ⟨a,c,_⟩ := sides hb
  have h : (({0,1} : Set (Fin 4)) ∩ {1,2}) = {1} := by
    ext k
    fin_cases k <;> simp
  rw [eligible_intersection square_inj hb a c (by decide),h,Set.image_singleton]

theorem opposite {b : Table 4} (hb : IsBottleneck square b) :
    Disjoint (segment ℝ (square 0) (square 1)) (segment ℝ (square 2) (square 3)) := by
  obtain ⟨a,_,c,_⟩ := sides hb
  apply eligible_disjoint square_inj hb a c
  apply Set.disjoint_left.mpr
  intro k
  fin_cases k <;> simp

/-- An open empty-disk criterion by itself permits both crossing diagonals. -/
theorem weak_crossing :
    DelaunayEdge square 0 2 ∧ DelaunayEdge square 1 3 ∧
    ((1/2,1/2) : Plane) ∈ openSegment ℝ (square 0) (square 2) ∩
      openSegment ℝ (square 1) (square 3) := by
  have eq (k : Fin 4) : distSq (1/2,1/2) (square k) = 1/2 := by
    fin_cases k <;> norm_num [square,distSq]
  refine ⟨⟨by decide,_,_,eq _,eq _,fun k => (eq k).ge⟩,
    ⟨by decide,_,_,eq _,eq _,fun k => (eq k).ge⟩,?_,?_⟩ <;>
    apply mem_open_iff.mpr <;> exact ⟨1/2,by norm_num [Set.mem_Ioo],by norm_num [square,three,interpolate]⟩

def line : Sites 3 := fun a => (a.val,0)

theorem line_inj : Function.Injective line := by
  intro i j
  fin_cases i <;> fin_cases j <;> intro h <;>
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h <;> norm_num [line] at h₁ h₂ ⊢

theorem gaps {b : Table 3} (hb : IsBottleneck line b) :
    Eligible line b 0 1 ∧ Eligible line b 1 2 ∧ ¬ Eligible line b 0 2 := by
  refine ⟨EligibleGraph.nearest hb (by decide) ?_,EligibleGraph.nearest hb (by decide) ?_,?_⟩
  · intro k
    fin_cases k <;> norm_num [line,distSq]
  · intro k
    fin_cases k <;> norm_num [line,distSq]
  intro e
  apply (task_E1 line_inj hb).no_site e 1
  exact mem_open_iff.mpr ⟨1/2,by norm_num [Set.mem_Ioo],by norm_num [line,interpolate]⟩

end EligibleExamples
end UltrametricPotentials
