import DescentMoves

/-!
# A finite averaging proof of common descent

If an average still violates a constraint, add the trial point indexed
by that constraint. The associated Euclidean vector sum has a nonnegative
squared length, whereas persistent failure gives an eventually negative
quadratic upper bound. This replaces convex separation and first variation.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Intrinsic
open Set Filter Topology

variable {I Y : Type*} [MetricSpace Y] {v : I → Plane} {g : I → Y} {B : Finset I} {y : Y}

theorem mean_step (G : CAT Y) (a b c : Y) {n : ℝ} (hn : 0 ≤ n) :
    (n+1) * dist (G.seg a b (1/(n+1))) c ^ 2 ≤ n * dist a c ^ 2 + dist b c ^ 2 := by
  have hp : 0 < n+1 := by linarith
  have ht : 1/(n+1) ∈ Icc (0:ℝ) 1 :=
    ⟨(div_pos zero_lt_one hp).le,(div_le_iff₀ hp).mpr (by linarith)⟩
  have e := mul_le_mul_of_nonneg_left (G.cn_to_short a b c ht) hp.le
  rw [dist_comm c, dist_comm c a, dist_comm c b,mul_add,← mul_assoc,← mul_assoc (n+1) (1/(n+1)),
    mul_sub,mul_div_cancel₀ _ hp.ne'] at e
  linarith only [e]

theorem average_descent (G : CAT Y) (y : Y) (hne : B.Nonempty)
    {w : I → Y} {k : ℝ} (hk : 0 < k)
    (h : ∀ i ∈ B, ∀ j ∈ B, dist (w j) (g i)^2 + k*dot (v i) (v j) < sq (v i)) :
    ∃ z : Y, ∀ i ∈ B, dist z (g i)^2 < sq (v i) := by
  have gaps : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i ∈ B, ∀ j ∈ B,
      dist (w j) (g i)^2 + k*dot (v i) (v j) ≤ sq (v i) - ε := by
    exact B.eventually_all.mpr fun i hi => B.eventually_all.mpr fun j hj =>
      (tiny_affine (sub_neg.mpr (h i hi j hj)) 1).mono fun ε he => by linarith only [he]
  obtain ⟨ε,hε,gap⟩ := small_pos gaps zero_lt_one
  obtain ⟨a,_,top⟩ := B.exists_max_image (fun i => k*sq (v i)) hne
  let M := k*sq (v a)
  by_contra! blocked
  have step (n : ℕ) : ∃ z : Y, ∃ V : Plane,
      k*sq V ≤ n*M - (n:ℝ)*(n-1)*ε ∧
      ∀ i ∈ B, n*(dist z (g i)^2 - sq (v i)) + k*dot V (v i) ≤ -(n:ℝ)*ε := by
    induction n with
    | zero =>
      refine ⟨y,(0,0),?_⟩
      simp [sq,dot]
    | succ n ih =>
      obtain ⟨z,V,bound,est⟩ := ih
      obtain ⟨j,hj,bad⟩ := blocked z
      have nn : (0:ℝ) ≤ n := Nat.cast_nonneg _
      have cross : k*dot V (v j) ≤ -(n:ℝ)*ε := by
        linarith only [est j hj,mul_nonneg nn (sub_nonneg.mpr bad)]
      have cap : k*sq (v j) ≤ M := top j hj
      refine ⟨G.seg z (w j) (1/((n:ℝ)+1)),lin 1 1 V (v j),?_,?_⟩
      · rw [sq_lin,Nat.cast_succ]
        linarith only [cross,cap,bound]
      · intro i hi
        rw [Nat.cast_succ,dot_lin,dot_comm (v j)]
        linarith only [mean_step G z (w j) (g i) nn,est i hi,gap i hi j hj]
  obtain ⟨n,hn⟩ := exists_nat_gt (M/ε+1)
  have nonneg : 0 ≤ M := mul_nonneg hk.le (sq_nn _)
  have pos : (0:ℝ) < n := by linarith [div_nonneg nonneg hε.1.le]
  have neg : M < ((n:ℝ)-1)*ε := (div_lt_iff₀ hε.1).mp (by linarith only [hn])
  obtain ⟨_,V,bound,_⟩ := step n
  linarith only [bound,mul_nonneg hk.le (sq_nn V),mul_lt_mul_of_pos_left neg pos]

theorem strict_descent (G : CAT Y) (hne : B.Nonempty) (h : StrictRays G v g y B)
    (eq : ∀ i ∈ B, dist y (g i)^2 = sq (v i)) (pos : ∀ i ∈ B, 0 < sq (v i)) :
    ∃ z : Y, ∀ i ∈ B, dist z (g i)^2 < sq (v i) := by
  obtain ⟨_,_,hk,moves⟩ := trial_moves G h eq pos
  exact average_descent G y hne hk moves

/-- A short final step retains the finitely many inactive constraints. -/
theorem restore_slack (G : CAT Y) {A : Finset I} {R : I → ℝ}
    (le : ∀ i ∈ A, dist y (g i)^2 ≤ R i)
    {z : Y} (lt : ∀ i ∈ A, dist y (g i)^2 = R i → dist z (g i)^2 < R i) :
    ∃ p : Y, ∀ i ∈ A, dist p (g i)^2 < R i := by
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i ∈ A,
      (1-t)*dist y (g i)^2 + t*dist z (g i)^2 < R i := by
    apply A.eventually_all.mpr
    intro i hi
    rcases (le i hi).lt_or_eq with less | eq
    · exact (tiny_affine (sub_neg.mpr less) (dist z (g i)^2 - dist y (g i)^2)).mono
        fun t e => by linarith only [e]
    · have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
      exact hp.mono fun t ht => by
        rw [eq]
        linarith only [mul_lt_mul_of_pos_left (lt i hi eq) ht]
  obtain ⟨t,ht,good⟩ := small_pos small zero_lt_one
  refine ⟨G.seg y z t,fun i hi => ?_⟩
  have e := G.cn_to_short y z (g i) ⟨ht.1.le,ht.2.le⟩
  rw [dist_comm (g i),dist_comm (g i) y,dist_comm (g i) z] at e
  exact e.trans_lt (good i hi)

end UltrametricPotentials.Intrinsic
