import ProductSides
/-!
# Section 6.2. Pulling the probability maps back from the product

The averaging formula is fixed before a cut or a pair of points is
chosen. The estimate uses the mean distance bound, so it does not
require nonexpansiveness of individual projections.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset Filter Topology
open scoped Classical

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {X : Model n}
  {z : Presentation n}

namespace DiskAverage
variable (A : DiskAverage X D lab)

/-- The common probability vector on the target product. -/
def blendMap (x : A.Product) : Weights q :=
  fun j => ∑ k, A.weight k * A.coordinates k (x.val k) j

theorem blend_nonneg (x : A.Product) (j : Fin q) : 0 ≤ A.blendMap x j :=
  sum_nonneg fun k _ => mul_nonneg (A.positive k).le ((A.valid k).nonneg _ j)

theorem blend_total (x : A.Product) : ∑ j, A.blendMap x j = 1 := by
  unfold blendMap
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl ?_) A.total
  intro k _
  rw [← mul_sum,(A.valid k).total,mul_one]

theorem blend_agrees {x : A.Product} {v : Weights q}
    (h : ∀ k, A.coordinates k (x.val k) = v) : A.blendMap x = v := by
  funext j
  simp only [blendMap,h,← sum_mul,A.total,one_mul]

theorem blend_corner (hi : i ≤ n) :
    A.blendMap (A.cornerTuple i) = UltrametricPotentials.vertex (lab (index n i)) :=
  A.blend_agrees fun k => (A.valid k).mark i hi

theorem blend_cut (x : A.Product) (c : Cut q) :
    cutValue D c (A.blendMap x) =
      ∑ k, A.weight k * cutValue D c (A.coordinates k (x.val k)) := by
  simp only [cutValue,blendMap,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  ring

theorem blend_cuts (c : Cut q) (x y : A.Product) :
    |cutValue D c (A.blendMap x) - cutValue D c (A.blendMap y)| ≤ diskK * dist x y := by
  rw [A.blend_cut,A.blend_cut,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (A.product_mean x y) diskK_pos.le)
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  rw [← mul_sub,abs_mul,abs_of_pos (A.positive k),mul_left_comm diskK]
  exact mul_le_mul_of_nonneg_left ((A.valid k).cuts c _ _) (A.positive k).le

theorem blend_bound (x y : A.Product) :
    cutNorm D.table (A.blendMap x - A.blendMap y) ≤ diskK * dist x y := by
  obtain ⟨c,e⟩ := (cutNorm_max D.size D.table (A.blendMap x - A.blendMap y)).1
  change |UltrametricPotentials.pairing (signed D.table c)
    (A.blendMap x - A.blendMap y)| = _ at e
  have h := A.blend_cuts c x y
  rwa [cut_diff,e] at h

/-- The formula in the manuscript, on the actual source quotient. -/
theorem pullback {G : X.Space → A.Product} (e : A.Extension G) :
    CoordinateMap X D lab (A.blendMap ∘ G) := by
  refine ⟨fun x => A.blend_nonneg (G x),fun x => A.blend_total (G x),?_,?_,?_⟩
  · intro i hi
    rw [Function.comp_apply,e.mark i hi,A.blend_corner hi]
  · intro i j s h t ht
    exact A.blend_agrees (A.extension_trace e (i:=i) (j:=j) ⟨s,h⟩ ht)
  intro c x y
  exact (A.blend_cuts c (G x) (G y)).trans (mul_le_mul_of_nonneg_left (e.short x y) diskK_pos.le)

end DiskAverage

/-- The inductive step, retaining the explicit product construction. -/
theorem product_step
    (lower : ∀ x y, costs D lab x y ≤ cornerDist X.pattern.faces n X.p x.val y.val)
    (ih : SmallerCoordinates n D) :
    ∃ (A : DiskAverage X D lab) (G : X.Space → A.Product),
      A.Extension G ∧ CoordinateMap X D lab (A.blendMap ∘ G) := by
  obtain ⟨A,_,_,_,_,G,e⟩ := task_D lower ih
  exact ⟨A,G,e,A.pullback e⟩

end UltrametricPotentials.Moments.Flip
