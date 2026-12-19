import Reroot

/-!
# Adding the individual angles

The argument below isolates the trigonometric identities used in the angle
sum. Lemma51.lean supplies every one of them for the usual radian measure.
The strict determinant test alone and the incidence arguments are independent
of trigonometric imports.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments
open Intrinsic Set

structure AngleScale where
  half : ℝ
  sin : ℝ → ℝ
  cos : ℝ → ℝ
  circle : ∀ x, sin x ^ 2 + cos x ^ 2 = 1
  cosSurj : SurjOn cos (Icc 0 half) (Icc (-1) 1)
  cosInj : InjOn cos (Icc 0 half)
  upper : ∀ x ∈ Icc 0 half, 0 ≤ sin x
  lower : ∀ x, half ≤ x → x ≤ half+half → sin x ≤ 0
  zero : sin 0 = 0
  cosAdd : ∀ x y, cos (x+y) = cos x*cos y - sin x*sin y
  sinAdd : ∀ x y, sin (x+y) = sin x*cos y + cos x*sin y

/-- Dot product and determinant specify an angle up to whole turns. -/
def Direction (g : AngleScale) (a b : Plane) (θ : ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ dot a b = d*g.cos θ ∧ det a b = d*g.sin θ

variable {a b c : Plane} {g : AngleScale} {α β : ℝ}

theorem Direction.length {d : ℝ} (x : dot a b = d*g.cos α) (y : det a b = d*g.sin α) :
    d^2 = Intrinsic.sq a * Intrinsic.sq b := by
  rw [← det_sq,x,y,mul_pow,mul_pow,← mul_add,g.circle,mul_one]

theorem Direction.unique (h : Direction g a b α) (k : Direction g a b β)
    (ha : α ∈ Icc 0 g.half) (hb : β ∈ Icc 0 g.half) : α = β := by
  obtain ⟨r,pr,x,y⟩ := h
  obtain ⟨s,ps,u,v⟩ := k
  have same := (sq_eq_sq₀ pr.le ps.le).mp ((Direction.length x y).trans
    (Direction.length u v).symm)
  subst s
  exact g.cosInj ha hb (mul_left_cancel₀ pr.ne' (x.symm.trans u))

theorem Direction.positive_sin (h : Direction g a b α) (pos : 0 < det a b) : 0 < g.sin α := by
  obtain ⟨r,pr,_,y⟩ := h
  rw [y] at pos
  exact pos_of_mul_pos_right pos pr.le

theorem Direction.add (h : Direction g a b α) (k : Direction g b c β) :
    Direction g a c (α+β) := by
  obtain ⟨r,pr,x,y⟩ := h
  obtain ⟨s,ps,u,v⟩ := k
  have pb : 0 < Intrinsic.sq b := pos_of_mul_pos_right
    ((Direction.length x y) ▸ sq_pos_of_pos pr : 0 < Intrinsic.sq a * Intrinsic.sq b) (sq_nn _)
  have dx : Intrinsic.sq b * dot a c = dot a b * dot b c - det a b * det b c := by
    unfold Intrinsic.sq dot det; ring
  have dy : Intrinsic.sq b * det a c = det a b * dot b c + dot a b * det b c := by
    unfold Intrinsic.sq dot det; ring
  rw [x,y,u,v] at dx dy
  refine ⟨r*s / Intrinsic.sq b,div_pos (mul_pos pr ps) pb,?_,?_⟩
  · apply mul_left_cancel₀ pb.ne'
    rw [dx,← mul_assoc (Intrinsic.sq b),mul_div_cancel₀ _ pb.ne',g.cosAdd]; ring
  · apply mul_left_cancel₀ pb.ne'
    rw [dy,← mul_assoc (Intrinsic.sq b),mul_div_cancel₀ _ pb.ne',g.sinAdd]; ring

/-- Positive orientation picks the unique minor sector with the given
Euclidean dot product and determinant. -/
theorem angle_exists (g : AngleScale) (h : 0 < det a b) :
    ∃ θ ∈ Ioo 0 g.half, Direction g a b θ := by
  have id := det_sq a b
  obtain ⟨r,hr,e⟩ := nonnegative_root _ (mul_nonneg (sq_nn a) (sq_nn b))
  have pr : 0 < r := lt_of_le_of_ne hr (by
    intro z; rw [← z] at e; linarith only [id,e,sq_pos_of_pos h,sq_nonneg (dot a b)])
  have le : |dot a b| ≤ r := by
    apply (sq_le_sq₀ (abs_nonneg _) hr).mp
    rw [sq_abs,e,← id]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have range : dot a b / r ∈ Icc (-1:ℝ) 1 := by
    obtain ⟨l,u⟩ := abs_le.mp le
    exact ⟨(le_div_iff₀ pr).mpr (by linarith only [l]),(div_le_one pr).mpr u⟩
  obtain ⟨θ,box,angle⟩ := g.cosSurj range
  have x : dot a b = r*g.cos θ := by rw [angle,mul_div_cancel₀ _ pr.ne']
  have y : det a b = r*g.sin θ := by
    apply (sq_eq_sq₀ h.le (mul_nonneg hr (g.upper θ box))).mp
    have sq := congrArg (fun w : ℝ => w^2) x
    dsimp only at sq
    rw [mul_pow] at sq ⊢
    linarith only [sq,id,e,congrArg (fun w => r^2*w) (g.circle θ)]
  have dir : Direction g a b θ := ⟨r,pr,x,y⟩
  have pos := dir.positive_sin h
  refine ⟨θ,⟨lt_of_le_of_ne box.1 ?_,lt_of_not_ge ?_⟩,dir⟩
  · intro eq; rw [← eq,g.zero] at pos; exact (lt_irrefl _ pos)
  · intro bad
    exact (not_le.mpr pos) (g.lower θ bad (by linarith only [box.1,box.2]))

def faceAngle (g : AngleScale) (a b : Plane) : ℝ := by
  classical
  exact if h : 0 < det a b then (angle_exists g h).choose else 0

theorem faceAngle_spec (g : AngleScale) (h : 0 < det a b) :
    faceAngle g a b ∈ Ioo 0 g.half ∧ Direction g a b (faceAngle g a b) := by
  unfold faceAngle
  rw [dif_pos h]; exact (angle_exists g h).choose_spec

theorem add_under_half (h : Direction g a b α) (k : Direction g b c β)
    (a1 : α ∈ Ioo 0 g.half) (b1 : β ∈ Ioo 0 g.half) (pos : 0 < det a c) :
    α + β ∈ Ioo 0 g.half := by
  have sine := (h.add k).positive_sin pos
  refine ⟨add_pos a1.1 b1.1,lt_of_not_ge fun bad => ?_⟩
  exact (not_le.mpr sine) (g.lower _ bad (add_le_add a1.2.le b1.2.le))

end UltrametricPotentials.Moments
