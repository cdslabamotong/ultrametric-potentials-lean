import FanConvexity

/-!
# A convex quadrilateral in the intrinsic disk

If four sides and one diagonal realize their Euclidean lengths, so
does the other diagonal. The CAT comparison bounds both legs via the
point of the existing diagonal over the Euclidean intersection.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments
open Intrinsic Set

theorem quad_meet {a b c d : Plane}
    (abc : 0 < area a b c) (acd : 0 < area a c d)
    (abd : 0 < area a b d) (bcd : 0 < area b c d) : Meet a c b d := by
  let m := area a b c + area a c d
  have hm : 0 < m := add_pos abc acd
  have alt : m = area a b d + area b c d := by
    unfold m area Tight.orient
    ring
  let t := area a b d / m
  let u := area a b c / m
  have ht : t ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos abd hm,(div_lt_one hm).mpr (by linarith only [alt,bcd])⟩
  have hu : u ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos abc hm,(div_lt_one hm).mpr (by unfold m; linarith only [acd])⟩
  refine ⟨t,ht,u,hu,?_⟩
  have balance (x : Plane → ℝ)
      (id : (area a b c + area a c d)*(x a-x b) +
        area a b d*(x c-x a) - area a b c*(x d-x b) = 0) :
      (1-t)*x a+t*x c = (1-u)*x b+u*x d := by
    apply mul_left_cancel₀ hm.ne'
    have y : m*t = area a b d := mul_div_cancel₀ _ hm.ne'
    have z : m*u = area a b c := mul_div_cancel₀ _ hm.ne'
    change m*(x a-x b) + _ - _ = 0 at id
    rw [← y,← z] at id
    linarith only [id]
  apply Prod.ext
  · exact balance Prod.fst (by unfold area Tight.orient; ring)
  · exact balance Prod.snd (by unfold area Tight.orient; ring)

variable {X : Type*} [MetricSpace X] {C : Finset X} {D : X → Plane}
  {a b c d : X}

theorem leg_bound (G : CAT X) (ab : Straight D a b) (ad : Straight D a d)
    (bd : Straight D b d) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    dist a (G.seg b d u)^2 ≤ distSq (D a) (point (D b) (D d) u) := by
  rw [point,chord_identity,show distSq (D a) (D b) = _ from ab,
    show distSq (D a) (D d) = _ from ad,show distSq (D b) (D d) = _ from bd]
  exact G.cn b d a u hu

theorem diagonal_straight (G : CAT X) (dev : Development D C)
    (ab : Straight D a b) (bc : Straight D b c) (cd : Straight D c d) (ad : Straight D a d)
    (bd : Straight D b d) (meet : Meet (D a) (D c) (D b) (D d)) : Straight D a c := by
  obtain ⟨t,ht,u,hu,eq⟩ := meet
  obtain ⟨r,hr,len⟩ := nonnegative_root (distSq (D a) (D c))
    (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have unit : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le,hu.2.le⟩
  have L := leg_bound G ab ad bd unit
  have R := leg_bound G bc.symm cd bd unit
  rw [← eq,show distSq (D a) (point (D a) (D c) t) = t^2 * distSq (D a) (D c) from by
    simp only [distSq,point,lin]; ring,← len,← mul_pow] at L
  rw [← eq,show distSq (D c) (point (D a) (D c) t) = (1-t)^2 * distSq (D a) (D c) from by
    simp only [distSq,point,lin]; ring,← len,← mul_pow,dist_comm] at R
  have l := (sq_le_sq₀ dist_nonneg (mul_nonneg ht.1.le hr)).mp L
  have k := (sq_le_sq₀ dist_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) hr)).mp R
  have upper : dist a c ≤ r := by linarith only [dist_triangle a (G.seg b d u) c,l,k]
  exact le_antisymm (dev.short a c) (len ▸ (sq_le_sq₀ dist_nonneg hr).mpr upper)

end UltrametricPotentials.Moments
