import FanSix

/-! A continuous piecewise affine test function certifies the distance
two even when the two developed endpoints agree. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace UltrametricPotentials.Moments.FanSix
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
variable {i j k : ℕ} {x y : Node} {s : ℝ}

def coeff (i j k : ℕ) : ℝ :=
  if k=i then -1 else if k=j then 1 else
  if k+1=i ∨ k=i+1 then -1/2 else if k+1=j ∨ k=j+1 then 1/2 else 0

def lift (i j : ℕ) : Config := fun k => if k=0 then (0,0) else (coeff i j k,0)
def test (i j : ℕ) (x : Node) := (position (lift i j) 7 x).1

theorem coeff_ok (gap : i+3 ≤ j) (k : ℕ) :
    4 * ((coeff i j k)^2 - coeff i j k * coeff i j (k+1) + (coeff i j (k+1))^2) ≤ 3 := by
  unfold coeff
  split_ifs <;> first | omega | norm_num

theorem dual_bound (a b u v : ℝ) (h : 4 * (a^2-a*b+b^2) ≤ 3) :
    (a*u+b*v)^2 ≤ u^2+u*v+v^2 := by
  have z : 0 ≤ u^2+u*v+v^2 := by nlinarith only [sq_nonneg (u+v),sq_nonneg u,sq_nonneg v]
  have e : 4*(a^2-a*b+b^2)*(u^2+u*v+v^2) =
      3*(a*u+b*v)^2 + ((a-2*b)*u+(2*a-b)*v)^2 := by ring
  linarith only [e,sq_nonneg ((a-2*b)*u+(2*a-b)*v),mul_le_mul_of_nonneg_right h z]

theorem test_apply (i j : ℕ) (lo : 0 < k) (hi : k < 7) (hx : InFace k x) :
    test i j x = x k * coeff i j k + x (k+1) * coeff i j (k+1) := by
  rw [test,on_face _ lo hi hx]
  simp [mix3,lift,lo.ne']

theorem test_step (gap : i+3 ≤ j) (lo : 0 < k) (hi : k < 7)
    (hx : InFace k x) (hy : InFace k y) :
    test i j y - test i j x ≤ length (position src 7 x) (position src 7 y) := by
  refine (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp ?_)
  rw [sq_abs,Real.sq_sqrt (distSq_nonneg _ _),face_sq lo hi hx hy]
  have e : test i j y - test i j x =
      coeff i j k * (y k - x k) + coeff i j (k+1) * (y (k+1) - x (k+1)) := by
    rw [test_apply i j lo hi hx,test_apply i j lo hi hy]
    ring
  rw [e]
  exact dual_bound _ _ _ _ (coeff_ok gap k)

theorem walk_bound (gap : i+3 ≤ j) (w : Walk src 7 x y s) :
    test i j y - test i j x ≤ s := by
  induction w with
  | start => simp
  | step _ a b u v ih => linarith only [ih,test_step gap a b u v]

theorem lower (hi : i ≤ 7) (hj : j ≤ 7) {d : ℝ}
    (h : ∀ s, Walk src 7 (corner i) (corner j) s → d ≤ s) :
    d ≤ dist (X.mark i) (X.mark j) := by
  rw [X.dist_mark hi hj]
  change d ≤ cornerDist (fanFaces 7) 7 src i j
  rw [fan_distance_eq]
  have bd := fan_boundary (n:=7) (by decide)
  obtain ⟨s,w⟩ := bd.join (bd.corner_in hi) (bd.corner_in hj) (position src 7)
  exact le_csInf (show {s | Walk src 7 (corner i) (corner j) s}.Nonempty from
    ⟨s,fan_steps.mp w⟩) (fun s hs => h s hs)

theorem chord_le (hi : i ≤ 7) (hj : j ≤ 7) :
    length (src i) (src j) ≤ dist (X.mark i) (X.mark j) := by
  apply lower hi hj
  intro s w
  simpa only [position_corner src hi,position_corner src hj] using w.lower

theorem far (lo : 0 < i) (gap : i+3 ≤ j) (hi : j ≤ 7) :
    dist (X.mark i) (X.mark j) = 2 := by
  have il : i ≤ 7 := by omega
  have jl : 0 < j := by omega
  apply le_antisymm
  · refine (dist_triangle _ (X.mark 0) _).trans_eq ?_
    rw [dist_comm,radial_unit lo il,radial_unit jl hi]
    norm_num
  apply lower il hi
  intro s w
  have h := walk_bound gap w
  have ne : j ≠ i := by omega
  rw [test,test,position_corner _ hi,position_corner _ il] at h
  norm_num [lift,lo.ne',jl.ne',coeff,ne] at h
  exact h

end UltrametricPotentials.Moments.FanSix
