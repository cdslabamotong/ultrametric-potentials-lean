import ConstrainedVariation
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Vary
open Intrinsic Perturb Filter Topology Finset
open scoped Classical
variable {X : Type*} [MetricSpace X] {n i j : ℕ}
  {D E U : X → Plane} {C : Finset X} {F : Finset (Set X)} {v : ℕ → X}
  {T : Triangulation (D ∘ v) n} {a b c : X} {s r : ℝ}

variable {p : Config} {σ d w cap : Moments.Table} {B : Coordinates D v n}

theorem side_projection (poly : PositivePolygon p n) (bal : Equilibrium p n σ)
    (diag : NonnegDiagonals n σ) {k : ℕ} (hk : k ≤ n) (hi : i ≤ n) (hj : j ≤ n)
    (prev : k+1 = i ∨ k = n ∧ i = 0) (next : i+1 = j ∨ i = n ∧ j = 0) : σ i j ≤ 0 := by
  by_contra! pos
  have hn := poly.1
  have above (r : ℕ) (hr : r ≤ n) (rk : r ≠ k) (ri : r ≠ i) :
      0 < area (p i) (p r) (p k) := by
    rw [rotate (p k) (p i) (p r)]
    exact poly.2 k hk i hi prev r hr rk ri
  have nonneg (r) (hr : r ∈ vertices n) : 0 ≤ moment p σ (p k) i r := by
    have bound := mem_vertices.mp hr
    by_cases same : r = i ∨ r = k
    · rcases same with rfl|rfl <;> simp [moment]
    apply mul_nonneg _ (above r bound (by omega) (by omega)).le
    by_cases eq : r = j
    · subst r; exact pos.le
    rcases lt_or_gt_of_ne (show i ≠ r by omega) with lt|gt
    · exact diag _ _ (by omega) bound (by omega)
    rw [bal.symm i hi r bound]
    exact diag _ _ (by omega) hi (by omega)
  have term : 0 < moment p σ (p k) i j := mul_pos pos (above j hj (by omega) (by omega))
  have le := single_le_sum nonneg (mem_vertices.mpr hj)
  rw [bal.row (p k) hi] at le
  exact not_le.mpr term le

theorem boundary_nonpos (poly : PositivePolygon p n) (bal : Equilibrium p n σ)
    (diag : NonnegDiagonals n σ) (lt : i < j) (le : j ≤ n) (adj : IsSide n i j) :
    σ i j ≤ 0 := by
  have hn := poly.1
  rcases adj with next|⟨rfl,rfl⟩
  · by_cases zero : i = 0
    · exact side_projection poly bal diag le_rfl (lt.le.trans le) le (.inr ⟨rfl,zero⟩) (.inl next)
    exact side_projection poly bal diag (k:=i-1) (by omega) (by omega) le (.inl (by omega)) (.inl next)
  rw [bal.symm 0 (by omega) j le]
  exact side_projection poly bal diag (k:=j-1) (by omega) le (by omega) (.inl (by omega)) (.inr ⟨rfl,rfl⟩)

theorem tight_sides (M : Indexed D C F v T) (size : 2 ≤ n) (pos : PositiveWeights n w)
    (old : Within n d cap (corners v)) (slack : Slack n d (corners v))
    (minim : Minimum B F d cap w) (lt : i < j) (le : j ≤ n) (adj : IsSide n i j) :
    corners v i j = d i j := by
  obtain ⟨η,bal,_,_,strict⟩ := equilibrium M size pos old slack minim
  have law := routed_law M pos η
  have poly := positive_of_disk M size bal law
  exact ((old i j lt le).1.eq_or_lt.resolve_right fun gap =>
    not_le.mpr (strict i j lt le adj gap) (boundary_nonpos poly bal law.nonneg lt le adj)).symm

end UltrametricPotentials.Moments.Vary
