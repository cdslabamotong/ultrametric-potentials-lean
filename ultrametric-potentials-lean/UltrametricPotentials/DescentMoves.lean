import RadialComparison
import ChordSweep

/-!
# Finite moves in lieu of first variation

Contraction at a common scale gives a strict inequality on all off-diagonal
pairs. A slight change in the coefficient also makes the diagonal strict.
Quadratic comparison then yields a family of trial points in the target.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Intrinsic
open Set Filter Topology

theorem tiny_affine {a : ℝ} (ha : a < 0) (b : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, a + t*b < 0 := by
  have h : Continuous (fun t : ℝ => a + t*b) :=
    continuous_const.add (continuous_id.mul continuous_const)
  exact ((h.tendsto 0).eventually_lt tendsto_const_nhds
    (show a + 0*b < 0 by simpa using ha)).filter_mono nhdsWithin_le_nhds

theorem small_pos {P : ℝ → Prop} (hp : ∀ᶠ t in 𝓝[>] (0:ℝ), P t) {c : ℝ} (hc : 0 < c) :
    ∃ t ∈ Ioo (0:ℝ) c, P t :=
  ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo (0:ℝ) c from Ioo_mem_nhdsGT hc).and hp).exists

variable {I Y : Type*} [MetricSpace Y] {v : I → Plane} {g : I → Y} {B : Finset I} {y : Y}

def StrictRays (G : CAT Y) (v : I → Plane) (g : I → Y) (y : Y) (B : Finset I) : Prop :=
  ∀ i ∈ B, ∀ j ∈ B, i ≠ j → ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ r, 0 < r → r ≤ d →
    dist (G.seg y (g i) r) (G.seg y (g j) r)^2 < r^2 * distSq (v i) (v j)

theorem common_scale {G : CAT Y} (h : StrictRays G v g y B) :
    ∃ d ∈ Ioo (0:ℝ) 1, ∀ i ∈ B, ∀ j ∈ B, i ≠ j →
      dist (G.seg y (g i) d) (G.seg y (g j) d)^2 < d^2 * distSq (v i) (v j) := by
  apply small_pos _ zero_lt_one
  apply B.eventually_all.mpr
  intro i hi
  apply B.eventually_all.mpr
  intro j hj
  by_cases e : i = j
  · exact Eventually.of_forall fun _ hne => (hne e).elim
  obtain ⟨d,hd,_,he⟩ := h i hi j hj e
  exact (show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) d from Ioc_mem_nhdsGT hd).mono
    (fun r hr _ => he r hr.1 hr.2)

/-- The reverse step along the first ray and a forward step along the second. -/
theorem trial_ineq (G : CAT Y) (y a b : Y) {d t : ℝ}
    (hd : d ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    d * dist (G.seg y (G.seg y b d) t) a ^ 2 ≤ d * dist y a ^ 2 +
      t * (dist (G.seg y a d) (G.seg y b d)^2 -
        d^2 * (dist y a^2 + dist y b^2) + t*d^2*dist y b^2) := by
  have du : d ∈ Icc (0:ℝ) 1 := ⟨hd.1.le,hd.2.le⟩
  let w := G.seg y (G.seg y b d) t
  let p := G.seg y a d
  have e : dist p a = (1-d)*dist y a := G.right y a du
  have tr := (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg)).mpr
    (dist_triangle_left w a p)
  rw [e] at tr
  have hs := G.cn y (G.seg y b d) p t ⟨ht.1.le,ht.2.le⟩
  rw [dist_comm p y,G.left y b du,show dist y p = d*dist y a from G.left _ _ du] at hs
  have slack := mul_nonneg (sub_nonneg.mpr hd.2.le)
    (sq_nonneg (dist p w - d*dist y a))
  change d * dist w a ^ 2 ≤ _
  linarith only [mul_le_mul_of_nonneg_left tr hd.1.le,slack,hs]

theorem trial_moves (G : CAT Y) (h : StrictRays G v g y B)
    (eq : ∀ i ∈ B, dist y (g i)^2 = sq (v i)) (pos : ∀ i ∈ B, 0 < sq (v i)) :
    ∃ w : I → Y, ∃ k : ℝ, 0 < k ∧ ∀ i ∈ B, ∀ j ∈ B,
      dist (w j) (g i)^2 + k*dot (v i) (v j) < sq (v i) := by
  obtain ⟨d,hd,con⟩ := common_scale h
  let M (i j : I) := dist (G.seg y (g i) d) (G.seg y (g j) d)^2 -
      d^2 * (sq (v i) + sq (v j))
  have all : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i ∈ B, ∀ j ∈ B,
      M i j + (2*d^2 - ε) * dot (v i) (v j) < 0 := by
    apply B.eventually_all.mpr
    intro i hi
    apply B.eventually_all.mpr
    intro j hj
    by_cases e : i = j
    · subst j
      have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
      apply hp.mono
      intro ε hε
      unfold M
      rw [dist_self,← show sq (v i) = dot (v i) (v i) from rfl]
      linarith only [mul_pos hε (pos i hi)]
    have neg : M i j + 2*d^2 * dot (v i) (v j) < 0 := by
      have z := con i hi j hj e
      rw [dist_formula] at z
      unfold M
      linarith only [z]
    exact (tiny_affine neg (-dot (v i) (v j))).mono fun ε hε => by linarith only [hε]
  obtain ⟨ε,hε,he⟩ := small_pos all (mul_pos (by norm_num : (0:ℝ)<2) (sq_pos_of_pos hd.1))
  let r := 2*d^2-ε
  have hr : 0 < r := sub_pos.mpr hε.2
  have more : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i ∈ B, ∀ j ∈ B,
      M i j + r*dot (v i) (v j) + t*(d^2*sq (v j)) < 0 := by
    exact B.eventually_all.mpr fun i hi => B.eventually_all.mpr fun j hj =>
      tiny_affine (he i hi j hj) _
  obtain ⟨t,ht,hsmall⟩ := small_pos more zero_lt_one
  refine ⟨fun j => G.seg y (G.seg y (g j) d) t, t*r/d, div_pos (mul_pos ht.1 hr) hd.1,?_⟩
  intro i hi j hj
  have tr := trial_ineq G y (g i) (g j) hd ht
  rw [eq i hi,eq j hj] at tr
  have neg := mul_neg_of_pos_of_neg ht.1 (hsmall i hi j hj)
  unfold M at neg
  apply lt_of_mul_lt_mul_left _ hd.1.le
  rw [mul_add,← mul_assoc, mul_div_cancel₀ _ hd.1.ne']
  linarith only [tr,neg]

end UltrametricPotentials.Intrinsic
