import SquareMixture

/-! The concrete average has a smaller, attained Lipschitz constant.
Group the masses in opposite pairs and use their sums and differences. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace UltrametricPotentials.SquareMixture
open EligibleExamples Hull Finset

def u (x : Plane) := x.1+x.2-1
def v (x : Plane) := x.1-x.2
def d (x : Plane) := (1+|u x|-|v x|)/2

theorem pairs (x : Plane) :
    mix x 0 + mix x 2 = d x ∧ mix x 2 - mix x 0 = u x ∧
    mix x 1 + mix x 3 = 1-d x ∧ mix x 1 - mix x 3 = v x := by
  have p : 2*max 0 (x.1+x.2-1) = u x+|u x| := by
    change 2 * max 0 (u x) = _
    rcases le_total 0 (u x) with h|h
    · rw [max_eq_right h,abs_of_nonneg h]; ring
    rw [max_eq_left h,abs_of_nonpos h]; ring
  have m : 2*min x.1 x.2 = x.1+x.2-|v x| := by
    unfold v
    rcases le_total x.1 x.2 with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
  change ((1-x.1-x.2+max 0 (x.1+x.2-1))+(1-x.1-x.2+min x.1 x.2))/2 +
    (max 0 (x.1+x.2-1)+min x.1 x.2)/2 = d x ∧ _
  simp [mix,plus,minus,bary,d]
  unfold u v at *
  constructor <;> first | linarith | (constructor <;> first | linarith | (constructor <;> linarith))

theorem pair_bound (a b A B : ℝ) (s : |a+b| ≤ A) (t : |a-b| ≤ B) :
    |a|+|b| ≤ max A B := by
  obtain ⟨s₁,s₂⟩ := abs_le.mp s
  obtain ⟨t₁,t₂⟩ := abs_le.mp t
  rcases le_total 0 a with l|l <;> rcases le_total 0 b with r|r <;>
    first | rw [abs_of_nonneg l,abs_of_nonneg r]; linarith [le_max_left A B]
          | rw [abs_of_nonneg l,abs_of_nonpos r]; linarith [le_max_right A B]
          | rw [abs_of_nonpos l,abs_of_nonneg r]; linarith [le_max_right A B]
          | rw [abs_of_nonpos l,abs_of_nonpos r]; linarith [le_max_left A B]

theorem scalar_bound (a b r : ℝ) (e : a^2+b^2 = 2*r^2) (hr : 0 ≤ r) :
    (max ((a+b)/2) a + max ((a+b)/2) b)/2 ≤ Real.sqrt 5/2*r := by
  have h (s t : ℝ) (eq : s^2+t^2 = 2*r^2) : (3*s+t)/4 ≤ Real.sqrt 5/2*r := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,div_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    nlinarith [sq_nonneg (s-3*t)]
  rcases le_total a b with l|l
  · rw [max_eq_left (by linarith : a ≤ (a+b)/2),max_eq_right (by linarith : (a+b)/2 ≤ b)]
    linarith [h b a (by linarith)]
  rw [max_eq_right (by linarith : (a+b)/2 ≤ a),max_eq_left (by linarith : b ≤ (a+b)/2)]
  linarith [h a b e]

theorem half_variation (x y : Plane) :
    1/2 * (∑ i, |(mix x - mix y) i|) ≤ Real.sqrt 5/2 * euclidean x y := by
  let a := |u x-u y|
  let b := |v x-v y|
  have m : |d x-d y| ≤ (a+b)/2 := by
    obtain ⟨p,q⟩ := abs_le.mp (abs_abs_sub_abs_le (u x) (u y))
    obtain ⟨l,r⟩ := abs_le.mp (abs_abs_sub_abs_le (v x) (v y))
    unfold d a b
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨a₁,a₂,a₃,a₄⟩ := pairs x
  obtain ⟨b₁,b₂,b₃,b₄⟩ := pairs y
  have ac := pair_bound (mix x 2 - mix y 2) (mix x 0 - mix y 0) ((a+b)/2) a
    (by rw [show mix x 2 - mix y 2 + (mix x 0 - mix y 0) = d x-d y by linarith]; exact m)
    (by rw [show mix x 2 - mix y 2 - (mix x 0 - mix y 0) = u x-u y by linarith])
  have bd := pair_bound (mix x 1 - mix y 1) (mix x 3 - mix y 3) ((a+b)/2) b
    (by rw [show mix x 1 - mix y 1 + (mix x 3 - mix y 3) = -(d x-d y) by linarith,abs_neg]; exact m)
    (by rw [show mix x 1 - mix y 1 - (mix x 3 - mix y 3) = v x-v y by linarith])
  have e : a^2+b^2 = 2*(euclidean x y)^2 := by
    unfold a b u v
    rw [sq_abs,sq_abs,(euclidean_spec x y).2,distSq]
    ring
  simp only [Fin.sum_univ_four,Pi.sub_apply]
  linarith only [ac,bd,scalar_bound a b _ e (euclidean_spec x y).1]

theorem cut_formula {b : Table 4} (hb : IsBottleneck square b) (x y : Plane) :
    cutNorm b (mix x - mix y) = 1/2 * ∑ i, |(mix x - mix y) i| :=
  cutNorm_equidistant (by decide) (hb.toUltra square_inj)
    (by simp [sum_sub_distrib,total]) (bottlenecks hb)

theorem improved_bound {b : Table 4} (hb : IsBottleneck square b) (x y : Plane) :
    cutNorm b (mix x - mix y) ≤ Real.sqrt 5/2 * euclidean x y := by
  rw [cut_formula hb]
  exact half_variation x y

end UltrametricPotentials.SquareMixture
