import RadialInduction
import Mathlib.Topology.MetricSpace.Basic

/-!
# CAT(0) comparison in squared distances

A chosen constant-speed segment for every pair, and the usual quadratic
CAT(0) comparison against every third point. Both source and target use
exactly this metric description. The target calculations require neither
angles nor a first-variation theorem.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Intrinsic
open Set

structure CAT (X : Type*) [MetricSpace X] where
  seg : X → X → ℝ → X
  start : ∀ a b, seg a b 0 = a
  stop : ∀ a b, seg a b 1 = b
  speed : ∀ a b s t, s ∈ Icc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 →
    dist (seg a b s) (seg a b t) = |s-t| * dist a b
  cn : ∀ a b z t, t ∈ Icc (0:ℝ) 1 →
    dist z (seg a b t)^2 ≤ (1-t)*dist z a^2 + t*dist z b^2 - t*(1-t)*dist a b^2

variable {X : Type*} [MetricSpace X] {s t : ℝ}
namespace CAT
variable (G : CAT X)

theorem left (a b : X) (ht : t ∈ Icc (0:ℝ) 1) : dist a (G.seg a b t) = t*dist a b := by
  have h := G.speed a b t 0 ht ⟨le_rfl,zero_le_one⟩
  rwa [G.start, sub_zero, abs_of_nonneg ht.1, dist_comm] at h

theorem right (a b : X) (ht : t ∈ Icc (0:ℝ) 1) :
    dist (G.seg a b t) b = (1-t)*dist a b := by
  have h := G.speed a b 1 t ⟨zero_le_one,le_rfl⟩ ht
  rwa [G.stop, abs_of_nonneg (sub_nonneg.mpr ht.2), dist_comm] at h

theorem on_segment {a b z : X} (ht : t ∈ Icc (0:ℝ) 1)
    (ha : dist a z = t * dist a b) (hb : dist z b = (1-t) * dist a b) :
    G.seg a b t = z := by
  have h := G.cn a b z t ht
  rw [dist_comm z a, ha, hb] at h
  exact (dist_eq_zero.mp (sq_eq_zero_iff.mp (by
    linarith only [h,sq_nonneg (dist z (G.seg a b t))]))).symm

theorem nested (a b : X) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    G.seg a (G.seg a b s) t = G.seg a b (s*t) := by
  have le := mul_le_of_le_one_right hs.1 ht.2
  have hh : s*t ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg hs.1 ht.1,le.trans hs.2⟩
  apply G.on_segment ht
  · rw [G.left a b hh, G.left a b hs]; ring
  · rw [G.speed _ _ _ _ hh hs, abs_of_nonpos (sub_nonpos.mpr le), G.left a b hs]; ring

theorem cn_to_short (a b z : X) (ht : t ∈ Icc (0:ℝ) 1) :
    dist z (G.seg a b t)^2 ≤ (1-t)*dist z a^2 + t*dist z b^2 :=
  (G.cn a b z t ht).trans (sub_le_self _
    (mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg _)))

theorem contract (y a b : X) (ht : t ∈ Icc (0:ℝ) 1) :
    dist (G.seg y a t) (G.seg y b t)^2 ≤ t^2 * dist a b^2 := by
  have first := G.cn y b (G.seg y a t) t ht
  rw [dist_comm _ y, G.left y a ht, dist_comm _ b] at first
  have second := G.cn y a b t ht
  rw [dist_comm b y,dist_comm b a] at second
  linarith only [first, mul_le_mul_of_nonneg_left second ht.1]

/-- A common radial contraction, then moving only one endpoint. -/
theorem shorten (y a b : X) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    dist (G.seg y a (s*t)) (G.seg y b s)^2 ≤
      t*dist (G.seg y a s) (G.seg y b s)^2 +
      (1-t)*s^2 * (dist y b^2 - t*dist y a^2) := by
  have h := G.cn y (G.seg y a s) (G.seg y b s) t ht
  rw [G.nested y a hs ht, dist_comm _ y, G.left y b hs, G.left y a hs,
    dist_comm (G.seg y b s) (G.seg y a s), dist_comm (G.seg y b s)] at h
  linarith only [h]

end CAT

/-- The best weighted upper bound on a squared distance through a third point. -/
theorem via_point (a b c : X) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    s*t*dist a b^2 ≤ (s+t)*(s*dist a c^2 + t*dist b c^2) := by
  have d := (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg)).mpr
    (dist_triangle_right a b c)
  linarith only [mul_le_mul_of_nonneg_left d (mul_pos hs ht).le,
    sq_nonneg (s*dist a c - t*dist b c)]

end UltrametricPotentials.Intrinsic
