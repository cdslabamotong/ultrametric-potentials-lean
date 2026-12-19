import Lemma52

/-!
# Exact check on the unit square with both stress signs

The stress is +1 along the diagonals and −1 along the sides.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments
namespace SquareCheck
open Finset

def points (i : ℕ) : Plane :=
  (if i = 1 ∨ i = 2 then 1 else 0, if 2 ≤ i then 1 else 0)

def weights (i j : ℕ) : ℝ :=
  if i = j then 0 else if i+j = 2 ∨ i+j = 4 then 1 else -1

theorem indices (i : ℕ) (h : i ≤ 3) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

theorem polygon : StrictPolygon points 3 := by
  refine ⟨by decide,1,?_⟩
  intro a ha b hb side c hc ca cb
  have edges : (a=0 ∧ b=1) ∨ (a=1 ∧ b=2) ∨ (a=2 ∧ b=3) ∨ (a=3 ∧ b=0) := by omega
  rcases edges with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases indices c hc with rfl|rfl|rfl|rfl <;> first | omega | norm_num [area,Tight.orient,points]

theorem balanced : Equilibrium points 3 weights := by
  constructor
  · intro i _ j _
    unfold weights
    by_cases h : i = j
    · subst j; rfl
    rw [if_neg h,if_neg (Ne.symm h),add_comm i j]
  · intro i hi
    rcases indices i hi with rfl|rfl|rfl|rfl <;>
      norm_num [vertices,sum_range_succ,weights,points]
  · intro i hi
    rcases indices i hi with rfl|rfl|rfl|rfl <;>
      norm_num [vertices,sum_range_succ,weights,points]

theorem diagonals : NonnegDiagonals 3 weights := by
  intro i j gap le diag
  have h : (i=0 ∧ j=2) ∨ (i=1 ∧ j=3) := by omega
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [weights]

theorem check_sign (z : FieldValues) : stressForm 3 weights z ≤ 0 :=
  lemma_5_2 polygon balanced diagonals z

theorem exact_form (z : FieldValues) :
    stressForm 3 weights z = -((z 0-z 1+z 2-z 3)^2) := by
  rw [stressForm,pairs,sum_filter,sum_product]
  norm_num [vertices,sum_range_succ,weights]
  ring

end SquareCheck
end UltrametricPotentials.Moments
