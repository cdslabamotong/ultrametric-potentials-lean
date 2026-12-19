import BinaryMaps
import AdmissibilityChecks
/-! Exact nonconstant test of both directions in a divided quadrilateral. No extension hypothesis is used. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j k l m r a b : ℕ} {M : Model n} {H : Pattern n} {p : Config}
  {A B C : Arm (Fin (n+1))} {L R : Faces} {I J : Finset ℕ}

namespace TwoLabel
open MetricCheck

def colors (x : Fin 4) : Fin 2 := if x.val=0 then 0 else 1

theorem valid (x y : Fin 4) :
    costs unitLabels colors x y ≤ cornerDist disk.pattern.faces 3 disk.p x.val y.val := by
  apply le_trans _ (MetricCheck.lower _ (Nat.le_of_lt_succ x.isLt) _ (Nat.le_of_lt_succ y.isLt))
  unfold costs
  change (if colors x = colors y then (0:ℝ) else 1) ≤ MetricCheck.cost x.val y.val
  by_cases e : label x.val = label y.val
  · have eq : colors x = colors y := by
      unfold label at e
      unfold colors
      split_ifs at e ⊢ <;> first | rfl | omega
    simp [MetricCheck.cost,e,eq]
  rw [MetricCheck.cost,if_neg e]
  split <;> norm_num

theorem diagonal :
    cornerDist disk.pattern.faces 3 disk.p 0 2 = costs unitLabels colors (index 3 0) (index 3 2) := by
  rw [MetricCheck.tight]
  norm_num [costs,unitLabels,MetricCheck.cost,label,colors,index]

theorem closing :
    cornerDist disk.pattern.faces 3 disk.p 3 0 = costs unitLabels colors (index 3 3) (index 3 0) := by
  rw [MetricCheck.dist_eq (by decide) (by decide)]
  norm_num [pts,costs,unitLabels,colors,index,length,distSq]

theorem quadrilateral :
    ∃ d : Division disk 0 2, ∃ f g φ,
      CoordinateMap d.left.child unitLabels (d.left.labels colors) f ∧
      CoordinateMap d.right.child unitLabels (d.right.labels colors) g ∧
      CoordinateMap disk unitLabels colors φ ∧
      (∀ x, φ (d.left.embed x) = f x) ∧ (∀ y, φ (d.right.embed y) = g y) ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, φ (disk.put (edgePoint 0 2 t)) = lineWeights 0 1 t) ∧
      φ (disk.put (edgePoint 0 2 (1/3))) 0 = 2/3 ∧
      φ (disk.put (edgePoint 0 2 (1/3))) 1 = 1/3 ∧
      φ (disk.put (edgePoint 3 0 (1/3))) 0 = 1/3 ∧
      φ (disk.put (edgePoint 3 0 (1/3))) 1 = 2/3 := by
  obtain ⟨d,_⟩ := MetricCheck.divided
  obtain ⟨f,hf⟩ := construct d.left.child (d.left.labels colors) (fun x y =>
    d.left.lower_symbols valid (Nat.le_of_lt_succ x.isLt) (Nat.le_of_lt_succ y.isLt))
  obtain ⟨g,hg⟩ := construct d.right.child (d.right.labels colors) (fun x y =>
    d.right.lower_symbols valid (Nat.le_of_lt_succ x.isLt) (Nat.le_of_lt_succ y.isLt))
  obtain ⟨φ,⟨h,l,r,seam⟩,_⟩ := glue_coordinates d valid diagonal hf hg
  refine ⟨d,f,g,φ,hf,hg,h,l,r,seam,?_⟩
  have ht : (1:ℝ)/3 ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  rw [seam _ ht,h.side _ _ (.inr ⟨rfl,rfl⟩) closing _ ht]
  norm_num [lineWeights,colors,index,UltrametricPotentials.vertex]

end TwoLabel

end UltrametricPotentials.Moments.Flip
