import ProjectionMinimum

/-! A pair of normal inequalities bounds both the displacement of the
nearest points and the difference of the two residual vectors. -/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Hull
open Intrinsic
open scoped Classical

variable {S : Set Plane} {x y z a c : Plane} {R : Plane → Plane}
  {n : ℕ} {p : Sites n} {b : Table n} {φ : Coordinates n}

/-- Firm nonexpansiveness in squared Euclidean units. -/
theorem Nearest.firm (h : Nearest S x a) (g : Nearest S y c) (cv : Convex ℝ S) :
    distSq a c + distSq (x - a) (y - c) ≤ distSq x y := by
  have identity : distSq x y = distSq a c + distSq (x - a) (y - c)
      - 2 * dot (rel a x) (rel a c) - 2 * dot (rel c y) (rel c a) := by
    simp only [distSq,Prod.fst_sub,Prod.snd_sub,dot,rel]
    ring
  rw [identity]
  linarith only [h.normal cv g.mem,g.normal cv h.mem]

theorem Nearest.short (h : Nearest S x a) (g : Nearest S y c) (cv : Convex ℝ S) :
    distSq a c ≤ distSq x y :=
  (le_add_of_nonneg_right (distSq_nonneg _ _)).trans (h.firm g cv)

theorem Nearest.fixes (h : Nearest S x a) (m : x ∈ S) : a = x := by
  apply zero_dist
  rw [distSq_comm]
  simpa only [distSq,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] using h.best x m

def Projects (S : Set Plane) (R : Plane → Plane) : Prop :=
  ∀ x, Nearest S x (R x)

theorem Projects.unique {Q : Plane → Plane} (h : Projects S R) (cv : Convex ℝ S)
    (g : Projects S Q) : R = Q := funext fun x => (h x).unique cv (g x)

theorem Projects.fixed (h : Projects S R) : R x = x ↔ x ∈ S :=
  ⟨fun e => e ▸ (h x).mem,fun m => (h x).fixes m⟩

theorem Projects.idempotent (h : Projects S R) : ∀ x, R (R x) = R x :=
  fun x => (h (R x)).fixes (h x).mem

theorem Projects.range (h : Projects S R) : Set.range R = S :=
  Set.ext fun x => ⟨by rintro ⟨y,rfl⟩; exact (h y).mem,fun m => ⟨x,(h x).fixes m⟩⟩

theorem Projects.nonexpanding (h : Projects S R) (cv : Convex ℝ S) (x y : Plane) :
    euclidean (R x) (R y) ≤ euclidean x y :=
  euclidean_le_iff.mpr ((h x).short (h y) cv)

/-- Only for the topology. Mathlib's real product distance is the
maximum of the coordinate distances. -/
theorem product_comparison (x y : Plane) :
    dist x y ^ 2 ≤ distSq x y ∧ distSq x y ≤ 2 * dist x y ^ 2 := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  let s := |x.1 - y.1|
  let t := |x.2 - y.2|
  have l := pow_le_pow_left₀ (show 0 ≤ s from abs_nonneg _) (le_max_left s t) 2
  have r := pow_le_pow_left₀ (show 0 ≤ t from abs_nonneg _) (le_max_right s t) 2
  have eq : distSq x y = s^2 + t^2 := by simp only [distSq,s,t,sq_abs]
  rw [eq]
  change max s t ^ 2 ≤ s ^ 2 + t ^ 2 ∧ s ^ 2 + t ^ 2 ≤ 2 * max s t ^ 2
  refine ⟨?_,by linarith only [l,r]⟩
  rcases max_choice s t with e|e <;> rw [e] <;> linarith only [sq_nonneg s,sq_nonneg t]

theorem Projects.continuous (h : Projects S R) (cv : Convex ℝ S) : Continuous R := by
  rw [Metric.continuous_iff]
  intro x ε pos
  refine ⟨ε / 2,half_pos pos,fun y near => ?_⟩
  apply (sq_lt_sq₀ dist_nonneg pos.le).mp
  have e := (product_comparison (R y) (R x)).1.trans
    (((h y).short (h x) cv).trans (product_comparison y x).2)
  have d := (sq_lt_sq₀ dist_nonneg (half_pos pos).le).mpr near
  linarith only [e,d,sq_nonneg ε]

end UltrametricPotentials.Hull
