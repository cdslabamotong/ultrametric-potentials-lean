import HullBounds

/-! Continuity and the signed potential bounds in the original units.
The norm estimate controls every coordinate using the minimum off-diagonal
distance. The Euclidean metric here is explicit, even though Plane carries
the product topology. -/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Hull
open Delaunay Dual Assembly Finset
open scoped Classical
open Moments.Reduce Moments.Flip Moments.Collapse Moments.Present
open Moments.Perturb Moments.Vary
variable {n : ℕ} {p : Sites n} {b : Table n} {F : Finset (Set (Fin n))}
  {A B C : Face F} {i j k : Fin n} {U : Finset (Face F)}
  {s t : ℕ} {r : ℝ} {x y z : Plane} {I J : Finset ℕ} {v w : Node}

variable {φ : Coordinates n}

theorem OnHull.potential_bound (h : OnHull p b φ) (hn : 2 ≤ n) (D : Cut n)
    (hx : x ∈ region p) (hy : y ∈ region p) :
    |UltrametricPotentials.potential b φ D x - UltrametricPotentials.potential b φ D y| ≤
      (2 / Real.sqrt 3) * euclidean x y := by
  rw [potential_difference]
  exact (le_cutNorm hn b _ D).trans (h.bound x hx y hy)

theorem OnHull.cut_bound (h : OnHull p b φ) (hn : 2 ≤ n) (D : Cut n)
    (hx : x ∈ region p) (hy : y ∈ region p) :
    3 * (UltrametricPotentials.potential b φ D x - UltrametricPotentials.potential b φ D y)^2 ≤
      4 * distSq x y :=
  (cut_bound_iff _ x y (Real.sqrt_nonneg 3) (Real.sq_sqrt (by norm_num))).mpr
    (h.potential_bound hn D hx hy)

theorem OnHull.coordinate_bound (h : OnHull p b φ) (hn : 2 ≤ n) (u : PositiveUltra b)
    (hx : x ∈ region p) (hy : y ∈ region p) (i : Fin n) :
    separation b / 2 * |φ y i - φ x i| ≤ diskK * euclidean x y := by
  have sum : ∑ k, (φ x - φ y) k = 0 := by
    simp only [Pi.sub_apply,sum_sub_distrib,h.total x hx,h.total y hy,sub_self]
  rw [abs_sub_comm]
  have one : |φ x i - φ y i| ≤ ∑ k, |(φ x - φ y) k| :=
    single_le_sum (f:=fun k => |(φ x - φ y) k|) (fun _ _ => abs_nonneg _) (mem_univ i)
  exact ((mul_le_mul_of_nonneg_left one (half_pos (separation_pos hn u)).le).trans
    (cutNorm_lower hn u sum)).trans (h.bound x hx y hy)

/-- One choice of radius works for every point and every coordinate. -/
theorem OnHull.modulus (h : OnHull p b φ) (hn : 2 ≤ n) (u : PositiveUltra b)
    (ε : ℝ) (ep : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ region p, ∀ y ∈ region p, distSq x y < δ ^ 2 →
      ∀ i, |φ y i - φ x i| < ε := by
  have pos := half_pos (separation_pos hn u)
  let δ := separation b / 2 * ε / diskK
  have dp : 0 < δ := div_pos (mul_pos pos ep) diskK_pos
  refine ⟨δ,dp,?_⟩
  intro x hx y hy lt i
  have near : euclidean x y < δ := (sq_lt_sq₀ (euclidean_spec x y).1 dp.le).mp
    (by rw [(euclidean_spec x y).2]; exact lt)
  have d := (lt_div_iff₀ diskK_pos).mp near
  rw [mul_comm _ diskK] at d
  exact lt_of_mul_lt_mul_left ((h.coordinate_bound hn u hx hy i).trans_lt d) pos.le

theorem OnHull.continuous (h : OnHull p b φ) (hn : 2 ≤ n) (u : PositiveUltra b) :
    ContinuousOn φ (region p) := by
  apply continuousOn_pi.mpr
  intro i x hx
  rw [Metric.continuousWithinAt_iff']
  intro ε ep
  obtain ⟨δ,dp,test⟩ := h.modulus hn u ε ep
  have cont : Continuous (distSq x) := by unfold distSq; fun_prop
  have near : ∀ᶠ y in nhdsWithin x (region p), distSq x y < δ^2 :=
    (cont.continuousWithinAt.eventually (gt_mem_nhds (show distSq x x < δ^2 by
      simp only [distSq,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]
      exact sq_pos_of_pos dp)))
  filter_upwards [self_mem_nhdsWithin,near] with y hy d
  rw [Real.dist_eq]
  exact test x hx y hy d i

end UltrametricPotentials.Hull
