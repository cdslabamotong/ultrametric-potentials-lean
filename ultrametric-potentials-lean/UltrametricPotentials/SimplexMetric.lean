import SeamTraces
import TightSegment
import NormConsequences
/-! A single probability simplex as a metric target for both smaller disks. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j k l m r a b : ℕ} {M : Model n} {H : Pattern n} {p : Config}
  {A B C : Arm (Fin (n+1))} {L R : Faces} {I J : Finset ℕ}

structure LabelMetric (q : ℕ) where
  table : UltrametricPotentials.Table q
  size : 2 ≤ q
  ultra : PositiveUltra table

structure MassVector {q : ℕ} (D : LabelMetric q) where
  weights : Weights q
  nonneg : ∀ k, 0 ≤ weights k
  total : ∑ k, weights k = 1

variable {q : ℕ} {D : LabelMetric q}

namespace MassVector

theorem ext {x y : MassVector D} (e : x.weights = y.weights) : x = y := by
  cases x; cases y; congr

theorem diff_sum (x y : MassVector D) : ∑ k, (x.weights - y.weights) k = 0 := by
  simp only [Pi.sub_apply,sum_sub_distrib,x.total,y.total,sub_self]

instance metric : MetricSpace (MassVector D) where
  dist x y := cutNorm D.table (x.weights - y.weights)
  dist_self x := (cutNorm_eq_zero D.size D.ultra (diff_sum x x)).mpr (sub_self _)
  dist_comm x y := by
    have h := cutNorm_homogeneous D.size D.table (y.weights - x.weights) (-1)
    simpa only [neg_one_smul,neg_sub,abs_neg,abs_one,one_mul] using h
  dist_triangle x y z := by
    have h := cutNorm_triangle D.size D.table (x.weights-y.weights) (y.weights-z.weights)
    rw [sub_add_sub_cancel] at h
    exact h
  eq_of_dist_eq_zero := fun {x y} e =>
    ext (sub_eq_zero.mp ((cutNorm_eq_zero D.size D.ultra (diff_sum x y)).mp e))

theorem distance (x y : MassVector D) :
    dist x y = cutNorm D.table (x.weights - y.weights) := rfl

def atom (D : LabelMetric q) (k : Fin q) : MassVector D :=
  ⟨UltrametricPotentials.vertex k,fun l => by
    unfold UltrametricPotentials.vertex
    split <;> simp,by simp [UltrametricPotentials.vertex]⟩

theorem dist_atom (k l : Fin q) : dist (atom D k) (atom D l) = D.table k l :=
  cutNorm_vertices D.size D.ultra k l

/-- Outside the interval the total function is immaterial. -/
def blend (x y : MassVector D) (t : ℝ) : MassVector D :=
  if h : t ∈ Set.Icc (0:ℝ) 1 then
    ⟨fun k => (1-t)*x.weights k + t*y.weights k,
      fun k => add_nonneg (mul_nonneg (sub_nonneg.mpr h.2) (x.nonneg k))
        (mul_nonneg h.1 (y.nonneg k)),by
          rw [sum_add_distrib,← mul_sum,← mul_sum,x.total,y.total]
          ring⟩
  else x

theorem blend_apply (x y : MassVector D) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (k : Fin q) :
    (blend x y t).weights k = (1-t)*x.weights k + t*y.weights k := by simp [blend,ht]

theorem blend_speed (x y : MassVector D) {s t : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (st : s ≤ t) :
    dist (blend x y s) (blend x y t) = (t-s)*dist x y := by
  have eq : (blend x y s).weights - (blend x y t).weights = (t-s) • (x.weights-y.weights) := by
    funext k
    rw [Pi.sub_apply,blend_apply _ _ hs,blend_apply _ _ ht,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
    ring
  rw [distance,distance,eq,cutNorm_homogeneous D.size,abs_of_nonneg (sub_nonneg.mpr st)]

def affine (D : LabelMetric q) : Interpolation (MassVector D) where
  path := blend
  start x y := by
    apply ext; funext k
    rw [blend_apply _ _ (show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩)]
    ring
  finish x y := by
    apply ext; funext k
    rw [blend_apply _ _ (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩)]
    ring
  reverse x y t ht := by
    apply ext; funext k
    rw [blend_apply _ _ (unit_reverse ht),blend_apply _ _ ht]
    ring
  speed x y _ hs _ ht st := (blend_speed x y hs ht st).le

end MassVector

end UltrametricPotentials.Moments.Flip
