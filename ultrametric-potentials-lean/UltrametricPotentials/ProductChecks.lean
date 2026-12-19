import DiskInduction
import EquilateralMinimum
/-!
# Checks of the metric, interpolation, and induction

Compare a segment with a singleton using weights 1/4 and 3/4.
The first projection really can expand distances. Also check the
directed closing side on a repeated-label collapsed disk.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset Filter Topology
open scoped Classical

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {X : Model n}
  {z : Presentation n}

namespace ProductCheck
open TraceTest MinimumCheck TwoLabel

def w (k : Fin 2) : ℝ := if k = 0 then 1/4 else 3/4

theorem positive (k : Fin 2) : 0 < w k := by unfold w; split <;> norm_num
theorem normalized : ∑ k, w k = 1 := by norm_num [Fin.sum_univ_two,w]

def flat (k : Fin 2) : Config := if k = 0 then foldPoint else fun _ => 0

abbrev Pair := WeightedProduct (fun k => pattern.boundary.Space (flat k)) w positive

def v (i : ℕ) : Pair := ⟨fun k => projection pattern.boundary (flat k) (corner i)⟩

theorem collapsed_product : CompactSpace Pair ∧ Nonempty (CAT Pair) := by
  letI : ∀ k, CompactSpace (pattern.boundary.Space (flat k)) :=
    fun k => ⟨QuotientDisk.compact pattern (flat k)⟩
  exact ⟨WeightedProduct.compact,⟨WeightedProduct.cat (fun k => QuotientDisk.cat pattern (flat k))⟩⟩

theorem factor_length (k : Fin 2) :
    dist ((v 0).val k) ((v 1).val k) = if k = 0 then 1 else 0 := by
  have s : RimSide 2 0 1 := .inl ⟨rfl,by decide⟩
  change dist (projection pattern.boundary (flat k) (corner 0))
    (projection pattern.boundary (flat k) (corner 1)) = _
  rw [projected_corner _ _ (by decide) (by decide),rim_distance _ _ s]
  unfold flat
  split <;> norm_num [foldPoint,length,distSq]

theorem unequal : dist (v 0) (v 1) = 1/2 := by
  apply (sq_eq_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mp
  rw [WeightedProduct.dist_sq,Fin.sum_univ_two,factor_length,factor_length]
  norm_num [w]

theorem strict_mean :
    ∑ k, w k * dist ((v 0).val k) ((v 1).val k) < dist (v 0) (v 1) := by
  rw [Fin.sum_univ_two,factor_length,factor_length,unequal]
  norm_num [w]

theorem expanding_projection : dist (v 0) (v 1) < dist ((v 0).val 0) ((v 1).val 0) := by
  rw [unequal,factor_length]
  norm_num

theorem identification : v 0 = v 2 := by
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [WeightedProduct.dist_sq]
  apply sum_eq_zero
  intro k _
  have h : dist ((v 0).val k) ((v 2).val k) = 0 := by
    change dist (projection pattern.boundary (flat k) (corner 0))
      (projection pattern.boundary (flat k) (corner 2)) = 0
    rw [dist_comm,projected_corner _ _ le_rfl (Nat.zero_le _),
      rim_distance _ _ (show RimSide 2 2 0 from .inr ⟨rfl,rfl⟩)]
    unfold flat
    split <;> norm_num [foldPoint,length,distSq]
  rw [h]
  ring

/-- With the last corner identified with the first, all parameters
of the closing side still satisfy the trace formula. -/
theorem folded_closing :
    ∃ φ : pattern.boundary.Space foldPoint → Weights 2,
      QuotientWeights pattern unitLabels colors (tightRim pattern foldPoint unitLabels colors)
        foldPoint φ ∧ ∀ t ∈ Set.Icc (0:ℝ) 1,
        φ (projection pattern.boundary foldPoint (edgePoint 2 0 t)) = UltrametricPotentials.vertex 1 := by
  have ok : Admissible pattern (occurrenceCosts unitLabels colors) (inputCaps input) foldPoint :=
    (folded_winner (w := fun _ _ => 1) (fun _ _ _ _ => zero_lt_one)).feasible
  obtain ⟨φ,h,_,_⟩ := disk_coordinates ok.1 (admissible_costs ok)
  refine ⟨φ,h,?_⟩
  intro t ht
  have s : RimSide 2 2 0 := .inr ⟨rfl,rfl⟩
  have eq : cornerDist pattern.faces 2 foldPoint 2 0 = occurrenceCosts unitLabels colors 2 0 := by
    rw [rim_distance _ _ s]
    norm_num [foldPoint,length,distSq,occurrenceCosts,costs,unitLabels,index,colors]
  rw [h.trace 2 0 s ⟨s,eq⟩ t ht]
  funext a
  change (1-t)*UltrametricPotentials.vertex (1 : Fin 2) a +
    t*UltrametricPotentials.vertex (1 : Fin 2) a = _
  ring

/-- A positive input with a tight nonconstant closing edge. -/
theorem equilateral_extension :
    ∃ (A : DiskAverage equilateralDisk discreteThree id) (G : equilateralDisk.Space → A.Product),
      A.Extension G ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ k,
        A.coordinates k ((G (equilateralDisk.put (edgePoint 2 0 t))).val k) = lineWeights 2 0 t := by
  have ok := (equilateral_winner (w := fun _ _ => 1) (fun _ _ _ _ => zero_lt_one)).feasible
  obtain ⟨A,G,e,_⟩ := product_step (X:=equilateralDisk) (admissible_costs ok) (all_smaller _ _)
  have s : (2,0) ∈ inputSides equilateralDisk discreteThree id := by
    refine ⟨.inr ⟨rfl,rfl⟩,?_⟩
    change cornerDist pattern.faces 2 equilateral 2 0 = occurrenceCosts discreteThree id 2 0
    rw [show cornerDist pattern.faces 2 equilateral 2 0 =
      cornerDist pattern.faces 2 equilateral 0 2 from travel_symm _ _ _ _,
      unit_sides (by decide : 0 < 2) le_rfl]
    exact discreteThree.ultra.symm _ _
  exact ⟨A,G,e,fun _ ht k => A.extension_trace e s ht k⟩

end ProductCheck
end UltrametricPotentials.Moments.Flip
