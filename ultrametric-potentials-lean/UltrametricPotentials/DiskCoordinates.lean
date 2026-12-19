import SimplexMetric
/-! All signed cuts from one coordinate map on the intrinsic quotient. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j k l m r a b : ℕ} {M : Model n} {H : Pattern n} {p : Config}
  {A B C : Arm (Fin (n+1))} {L R : Faces} {I J : Finset ℕ}
variable {q : ℕ} {D : LabelMetric q}
variable {lab : Fin (n+1) → Fin q} {φ : M.Space → Weights q}
open MassVector

def diskK : ℝ := 2 / Real.sqrt 3

theorem diskK_pos : 0 < diskK := by unfold diskK; positivity

def targets (D : LabelMetric q) (lab : Fin (n+1) → Fin q) := fun k => atom D (lab k)

def costs (D : LabelMetric q) (lab : Fin (n+1) → Fin q) :=
  fun i j => D.table (lab i) (lab j)

def cutValue (D : LabelMetric q) (c : Cut q) (x : Weights q) :=
  ∑ k, signed D.table c k * x k

theorem cut_diff (c : Cut q) (x y : Weights q) :
    cutValue D c x - cutValue D c y =
      UltrametricPotentials.pairing (signed D.table c) (x-y) := by
  simp only [cutValue,UltrametricPotentials.pairing,Pi.sub_apply,mul_sub,sum_sub_distrib]

def lineWeights (a b : Fin q) (t : ℝ) : Weights q :=
  fun k => (1-t)*UltrametricPotentials.vertex a k + t*UltrametricPotentials.vertex b k

structure CoordinateMap (M : Model n) (D : LabelMetric q) (lab : Fin (n+1) → Fin q)
    (φ : M.Space → Weights q) : Prop where
  nonneg : ∀ x k, 0 ≤ φ x k
  total : ∀ x, ∑ k, φ x k = 1
  corner : ∀ k ≤ n, φ (M.mark k) = UltrametricPotentials.vertex (lab (index n k))
  side : ∀ k l, RimSide n k l →
    cornerDist M.pattern.faces n M.p k l = costs D lab (index n k) (index n l) →
    ∀ t ∈ Set.Icc (0:ℝ) 1, φ (M.put (edgePoint k l t)) =
      lineWeights (lab (index n k)) (lab (index n l)) t
  cuts : ∀ c x y, |cutValue D c (φ x) - cutValue D c (φ y)| ≤ diskK * dist x y

namespace CoordinateMap

theorem bound (h : CoordinateMap M D lab φ) (x y : M.Space) :
    cutNorm D.table (φ x - φ y) ≤ diskK * dist x y := by
  obtain ⟨c,e⟩ := (cutNorm_max D.size D.table (φ x - φ y)).1
  change |UltrametricPotentials.pairing (signed D.table c) (φ x - φ y)| = _ at e
  have a := h.cuts c x y
  rw [cut_diff,e] at a
  exact a

theorem continuous (h : CoordinateMap M D lab φ) (k : Fin q) :
    Continuous (fun x => φ x k) := by
  have pos := half_pos (separation_pos D.size D.ultra)
  rw [Metric.continuous_iff]
  intro x ε ep
  refine ⟨separation D.table / 2 * ε / diskK,div_pos (mul_pos pos ep) diskK_pos,?_⟩
  intro y hy
  rw [Real.dist_eq]
  have sum : ∑ l, (φ y - φ x) l = 0 := by
    simp only [Pi.sub_apply,sum_sub_distrib,h.total,sub_self]
  have one : |φ y k - φ x k| ≤ ∑ l, |(φ y - φ x) l| :=
    single_le_sum (f:=fun l => |(φ y - φ x) l|) (fun _ _ => abs_nonneg _) (mem_univ k)
  have lt := (lt_div_iff₀ diskK_pos).mp hy
  rw [mul_comm _ diskK] at lt
  exact lt_of_mul_lt_mul_left
    (((mul_le_mul_of_nonneg_left one pos.le).trans (cutNorm_lower D.size D.ultra sum)).trans_lt
      ((h.bound _ _).trans_lt lt)) pos.le

def lift (h : CoordinateMap M D lab φ) (x : M.Space) : MassVector D :=
  ⟨φ x,h.nonneg x,h.total x⟩

theorem realizes (h : CoordinateMap M D lab φ) :
    Realizes M (targets D lab) (costs D lab) diskK (MassVector.affine D) h.lift := by
  refine ⟨h.bound,fun k hk => MassVector.ext (h.corner k hk),?_⟩
  intro k l s e t ht
  apply MassVector.ext
  change φ _ = (MassVector.blend _ _ t).weights
  rw [h.side k l s e t ht]
  funext x
  rw [MassVector.blend_apply _ _ ht]
  rfl

end CoordinateMap

theorem Realizes.coordinates {f : M.Space → MassVector D}
    (h : Realizes M (targets D lab) (costs D lab) diskK (MassVector.affine D) f) :
    CoordinateMap M D lab (fun x => (f x).weights) := by
  refine ⟨fun x => (f x).nonneg,fun x => (f x).total,?_,?_,?_⟩
  · intro k hk
    rw [h.mark _ hk]
    rfl
  · intro k l s e t ht
    rw [h.side _ _ s e t ht]
    exact funext (MassVector.blend_apply _ _ ht)
  intro c x y
  rw [cut_diff]
  exact (le_cutNorm D.size D.table _ c).trans (h.lip x y)

end UltrametricPotentials.Moments.Flip
