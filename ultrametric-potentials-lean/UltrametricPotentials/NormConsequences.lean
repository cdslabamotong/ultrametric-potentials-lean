import ClusterNorm

/-!
# Consequences of equation (2.1)

We give the individual norm laws, the quantitative lower bound with the
actual minimum off-diagonal distance, and equality for equidistant labels.
The final equivalences connect this norm with the simultaneous cut bound.
-/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials
open Finset

variable {n : ℕ} {b : Table n} {z : Weights n}

def offDiagonal (b : Table n) : Set ℝ :=
  {s | ∃ i j, i ≠ j ∧ b i j = s}

def separation (b : Table n) : ℝ := sInf (offDiagonal b)

theorem separation_min (hn : 2 ≤ n) (b : Table n) :
    IsLeast (offDiagonal b) (separation b) := by
  let F := ((univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n))).filter (fun ij => ij.1 ≠ ij.2)
  have mem (i j : Fin n) : (i,j) ∈ F ↔ i ≠ j := by simp [F]
  obtain ⟨i, _, j, _, hne⟩ := one_lt_card.mp
    (show 1 < (univ : Finset (Fin n)).card by rw [card_fin]; omega)
  obtain ⟨⟨a,d⟩, had, hm⟩ := F.exists_min_image (fun ij => b ij.1 ij.2)
    ⟨(i,j), (mem i j).mpr hne⟩
  have least : IsLeast (offDiagonal b) (b a d) := by
    refine ⟨⟨a, d, (mem _ _).mp had, rfl⟩, ?_⟩
    rintro _ ⟨k, l, hkl, rfl⟩
    exact hm (k,l) ((mem k l).mpr hkl)
  rw [separation, least.csInf_eq]
  exact least

theorem separation_pos (hn : 2 ≤ n) (u : PositiveUltra b) : 0 < separation b := by
  obtain ⟨i, j, hij, e⟩ := (separation_min hn b).1
  exact (u.pos hij).trans_le e.le

/-- A singleton's parent height is an actual off-diagonal distance. -/
theorem singleton_weight (hn : 2 ≤ n) (u : PositiveUltra b) (i : Fin n) :
    height b (parent b {i}) ∈ offDiagonal b := by
  have ho := singleton_outside hn i
  obtain ⟨j, hj, e⟩ := nearest_mem b i ho
  rw [((u.singleton i).parent_ball u ho (mem_singleton_self i)).2]
  exact ⟨i, j, fun he => (mem_compl.mp hj) (mem_singleton.mpr he.symm), e⟩

theorem cutNorm_lower (hn : 2 ≤ n) (u : PositiveUltra b) (hz : ∑ i, z i = 0) :
    separation b / 2 * (∑ i, |z i|) ≤ cutNorm b z := by
  have lower : separation b * (∑ i, |z i|) ≤ score b z (singles n) := by
    rw [mul_sum, score, singles, sum_image]
    · apply sum_le_sum
      intro i _
      rw [mass, sum_singleton]
      exact mul_le_mul_of_nonneg_right
        ((separation_min hn b).2 (singleton_weight hn u i)) (abs_nonneg _)
    · exact fun _ _ _ _ he => singleton_inj.mp he
  have h := lower.trans ((singles_partition hn u).le_maxScore hn u z)
  rw [cluster_partition_identity hn u hz]
  linarith

theorem cutNorm_nonneg (hn : 2 ≤ n) (b : Table n) (z : Weights n) :
    0 ≤ cutNorm b z := by
  obtain ⟨D⟩ := cut_exists hn
  exact (abs_nonneg _).trans (le_cutNorm hn b z D)

theorem cutNorm_eq_zero (hn : 2 ≤ n) (u : PositiveUltra b) (hz : ∑ i, z i = 0) :
    cutNorm b z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have nn : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ |z i| := fun i _ => abs_nonneg _
    have total : (∑ i, |z i|) = 0 := by
      apply le_antisymm _ (sum_nonneg nn)
      by_contra! pos
      have strict := mul_pos (div_pos (separation_pos hn u) (by norm_num : (0:ℝ) < 2)) pos
      exact (strict.trans_le (cutNorm_lower hn u hz)).ne h.symm
    funext i
    exact abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg nn).mp total i (mem_univ _))
  · rintro rfl
    obtain ⟨D, e⟩ := (cutNorm_max hn b 0).1
    rw [← e]
    simp [pairing]

theorem cutNorm_triangle (hn : 2 ≤ n) (b : Table n) (z w : Weights n) :
    cutNorm b (z + w) ≤ cutNorm b z + cutNorm b w := by
  obtain ⟨D, e⟩ := (cutNorm_max hn b (z + w)).1
  have add : pairing (signed b D) (z + w) =
      pairing (signed b D) z + pairing (signed b D) w := by
    simp only [pairing, Pi.add_apply, mul_add, sum_add_distrib]
  change |pairing (signed b D) (z + w)| = _ at e
  rw [← e, add]
  exact (abs_add_le _ _).trans (add_le_add (le_cutNorm hn b z D) (le_cutNorm hn b w D))

theorem cutNorm_homogeneous (hn : 2 ≤ n) (b : Table n) (z : Weights n) (a : ℝ) :
    cutNorm b (a • z) = |a| * cutNorm b z := by
  have sm (D : Cut n) : |pairing (signed b D) (a • z)| = |a| * |pairing (signed b D) z| := by
    have e : pairing (signed b D) (a • z) = a * pairing (signed b D) z := by
      rw [pairing, pairing, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
    rw [e, abs_mul]
  apply le_antisymm
  · obtain ⟨D, e⟩ := (cutNorm_max hn b (a • z)).1
    change |pairing (signed b D) (a • z)| = _ at e
    rw [← e, sm]
    exact mul_le_mul_of_nonneg_left (le_cutNorm hn b z D) (abs_nonneg _)
  · obtain ⟨D, e⟩ := (cutNorm_max hn b z).1
    change |pairing (signed b D) z| = _ at e
    rw [← e, ← sm]
    exact le_cutNorm hn b (a • z) D

/-- Exact value in the equidistant case. -/
theorem cutNorm_equidistant (hn : 2 ≤ n) (u : PositiveUltra b) (hz : ∑ i, z i = 0)
    {d : ℝ} (hd : ∀ i j, i ≠ j → b i j = d) :
    cutNorm b z = d / 2 * ∑ i, |z i| := by
  obtain ⟨a, k, hne, e⟩ := (separation_min hn b).1
  have eq : separation b = d := e.symm.trans (hd _ _ hne)
  have pos : 0 < d := eq ▸ separation_pos hn u
  apply le_antisymm
  · obtain ⟨D, h⟩ := (cutNorm_max hn b z).1
    have magnitude (i : Fin n) : |signed b D i| = d / 2 := by
      by_cases hi : i ∈ D.side
      · obtain ⟨j, hj, hj'⟩ := nearest_mem b i D.outside
        have ne : i ≠ j := fun he => (mem_compl.mp hj) (he ▸ hi)
        rw [signed_in b hi, ← hj', hd i j ne, abs_of_pos (div_pos pos (by norm_num))]
      · obtain ⟨j, hj, hj'⟩ := nearest_mem b i D.inside
        have ne : i ≠ j := fun he => hi (he.symm ▸ hj)
        rw [signed_out b hi, ← hj', hd i j ne, neg_div, abs_neg,
          abs_of_pos (div_pos pos (by norm_num))]
    change |pairing (signed b D) z| = _ at h
    rw [← h, pairing, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact sum_le_sum fun i _ => by rw [abs_mul, magnitude]
  · rw [← eq]
    exact cutNorm_lower hn u hz

/-- The very same coordinates produce the cut differences. -/
theorem potential_difference (b : Table n) (φ : Coordinates n) (D : Cut n) (x y : Plane) :
    potential b φ D x - potential b φ D y = pairing (signed b D) (φ x - φ y) := by
  simp only [potential, pairing, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem difference_zero_sum {φ : Coordinates n} (h : ∀ x, (∑ i, φ x i) = 1) (x y : Plane) :
    ∑ i, (φ x - φ y) i = 0 := by
  simp only [Pi.sub_apply, sum_sub_distrib, h, sub_self]

/-- A simultaneous Lipschitz estimate is precisely a cut-norm estimate. -/
theorem simultaneous_iff_norm (hn : 2 ≤ n) (b : Table n) (φ : Coordinates n) (K : ℝ) :
    (∀ (D : Cut n) (x y : Plane),
      |potential b φ D x - potential b φ D y| ≤ K * euclidean x y) ↔
    ∀ x y : Plane, cutNorm b (φ x - φ y) ≤ K * euclidean x y := by
  constructor
  · intro h x y
    obtain ⟨D, e⟩ := (cutNorm_max hn b (φ x - φ y)).1
    change |pairing (signed b D) (φ x - φ y)| = _ at e
    have a := h D x y
    rw [potential_difference, e] at a
    exact a
  · intro h D x y
    rw [potential_difference]
    exact (le_cutNorm hn b _ D).trans (h x y)

/-- The last field of IsExtension is equivalent to a bound on every
partition score. Here r is the nonnegative square root of three. -/
theorem simultaneous_iff_partitions (hn : 2 ≤ n) (u : PositiveUltra b)
    {φ : Coordinates n} (h : ∀ x, (∑ i, φ x i) = 1) {r : ℝ} (hr : 0 ≤ r) (he : r ^ 2 = 3) :
    (∀ (D : Cut n) (x y : Plane),
      3 * (potential b φ D x - potential b φ D y) ^ 2 ≤ 4 * distSq x y) ↔
    ∀ (x y : Plane) (P : Blocks n), ProperPartition b P →
      (1 / 2 : ℝ) * score b (φ x - φ y) P ≤ (2 / r) * euclidean x y := by
  simp only [cut_bound_iff _ _ _ hr he]
  rw [simultaneous_iff_norm hn b φ (2 / r)]
  constructor
  · intro ha x y P hp
    have a := ha x y
    rw [cluster_partition_identity hn u (difference_zero_sum h x y)] at a
    exact (mul_le_mul_of_nonneg_left (hp.le_maxScore hn u _) (by norm_num)).trans a
  · intro ha x y
    rw [cluster_partition_identity hn u (difference_zero_sum h x y)]
    obtain ⟨P, hp, e⟩ := (maxScore_max hn u (φ x - φ y)).1
    rw [← e]
    exact ha x y P hp

end UltrametricPotentials
