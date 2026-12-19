import LineExtension

/-!
# Simultaneous Lipschitz extension of ultrametric potentials

The original target in Theorem11.lean follows directly from the E6
reduction and the E7 construction. The last theorem unpacks it using
ordinary Euclidean lengths and continuity into a finite product. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials

theorem theorem11 : Theorem11 :=
  Hull.theorem11_iff_collinear_hull.mpr Collinear.task_E7

variable {n : ℕ} {p : Sites n} {b : Table n} {φ : Coordinates n}

theorem theorem11_fixed (hn : 2 ≤ n) (hp : Function.Injective p) (hb : IsBottleneck p b) :
    ∃ φ, IsExtension p b φ :=
  theorem11_iff.mp theorem11 n hn p hp b hb

theorem IsExtension.continuous_map (h : IsExtension p b φ) : Continuous φ := by
  apply continuous_pi
  intro i
  rw [Metric.continuous_iff]
  intro x ε ep
  obtain ⟨δ,dp,test⟩ := h.continuous x i ε ep
  refine ⟨δ / 2,half_pos dp,fun y near => ?_⟩
  rw [Real.dist_eq]
  apply test
  rw [distSq_comm]
  have m := (sq_lt_sq₀ dist_nonneg (half_pos dp).le).mpr near
  linarith only [(Hull.product_comparison y x).2,m,sq_nonneg δ]

theorem IsExtension.ordinary_cut (h : IsExtension p b φ) (D : Cut n) (x y : Plane) :
    |potential b φ D x - potential b φ D y| ≤ (2 / Real.sqrt 3) * euclidean x y :=
  (cut_bound_iff _ x y (Real.sqrt_nonneg 3) (Real.sq_sqrt (by norm_num))).mp
    (h.cut_bound D x y)

/-- The same continuous probability field works for all eligible
pairs and all nontrivial cuts. The table is supplied by the theorem. -/
theorem theorem11_explicit (hn : 2 ≤ n) (hp : Function.Injective p) :
    ∃ b, IsBottleneck p b ∧ ∃ φ : Coordinates n,
      Continuous φ ∧ (∀ x i, 0 ≤ φ x i) ∧ (∀ x, ∑ i, φ x i = 1) ∧
      (∀ i, φ (p i) = vertex i) ∧
      (∀ i j, i ≠ j → euclidean (p i) (p j) = b i j →
        ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ k,
          φ (interpolate (p i) (p j) t) k = (1-t)*vertex i k + t*vertex j k) ∧
      (∀ (D : Cut n) (x y : Plane),
        |potential b φ D x - potential b φ D y| ≤ (2 / Real.sqrt 3) * euclidean x y) := by
  obtain ⟨b,hb,φ,h⟩ := theorem11 n hn p hp
  exact ⟨b,hb,φ,h.continuous_map,h.nonneg,h.sum_one,fun i => funext (h.at_site i),
    fun _ _ d e t ht => h.on_segment _ _ ((eligible_iff_length hb).mpr ⟨d,e⟩) t ht.1 ht.2,
    h.ordinary_cut⟩

end UltrametricPotentials
