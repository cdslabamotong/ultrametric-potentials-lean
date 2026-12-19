import CollapsedMetric

/-!
# Uniform continuity and uniform convergence on the fixed domain
The displacement in the quantitative theorem uses Euclidean lengths.
The product topology only enters to convert that estimate into convergence.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Collapse
open Finset Perturb Vary Filter Topology
open scoped Classical
variable {X : Type*} {F : Finset (Set X)} {D E : X → Plane} {a b c : X}
  {k n i j : ℕ} {s t ε : ℝ} {p q : Config}
variable {K : Faces}

open Uniformity

theorem delta_exists (m : ℕ) (h : 0 < ε) : ∃ δ > 0, 2*(m:ℝ)*δ < ε := by
  let δ := ε/(2*(m:ℝ)+1)
  have pos : 0 < δ := div_pos h (by positivity)
  have eq : δ*(2*(m:ℝ)+1) = ε := div_mul_cancel₀ _ (by positivity)
  exact ⟨δ,pos,by linarith only [pos,eq]⟩

theorem length_of_close {x y : Plane} (h : 0 < ε) (le : dist x y < ε/2) :
    length x y ≤ ε := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff] at le
  have l := (sq_le_sq₀ (abs_nonneg _) (half_pos h).le).mpr le.1.le
  have r := (sq_le_sq₀ (abs_nonneg _) (half_pos h).le).mpr le.2.le
  rw [sq_abs] at l r
  rw [length,Real.sqrt_le_iff,distSq]
  exact ⟨h.le,by nlinarith only [l,r,sq_nonneg ε]⟩

theorem nearby_vertices (n : ℕ) (h : 0 < ε) :
    ∀ᶠ r in 𝓤 Config, ∀ i ≤ n, length (r.1 i) (r.2 i) ≤ ε := by
  simp only [← mem_vertices]
  apply (Finset.eventually_all _).mpr
  intro i _
  have eval := Pi.uniformContinuous_proj (fun _ : ℕ => Plane) i
  have ev : ∀ᶠ r in 𝓤 Config, dist (r.1 i) (r.2 i) < ε/2 :=
    Metric.uniformity_basis_dist.tendsto_right_iff.mp eval _ (half_pos h)
  exact ev.mono fun _ e => length_of_close h e

/-- One entourage controls all pairs of material points simultaneously. -/
theorem uniform_on_disk (H : Boundary K n) (h : 0 < ε) :
    ∀ᶠ r in 𝓤 Config, ∀ x y : Point K,
      |diskDist K n r.1 x y - diskDist K n r.2 x y| < ε := by
  obtain ⟨δ,hδ,small⟩ := delta_exists K.card h
  filter_upwards [nearby_vertices n hδ] with r hr x y
  exact (section_5_1_eps H hr x y).trans_lt small

theorem disk_uniformContinuous (H : Boundary K n) (x y : Point K) :
    UniformContinuous (fun p => diskDist K n p x y) := by
  apply Metric.uniformity_basis_dist.tendsto_right_iff.mpr
  intro ε pos
  filter_upwards [uniform_on_disk H pos] with r h
  exact (Real.dist_eq _ _).trans_lt (h x y)

theorem vertices_close {ι : Type*} {l : Filter ι} {P : ι → Config}
    (h : ∀ i ≤ n, Tendsto (fun j => P j i) l (𝓝 (p i))) (pos : 0 < ε) :
    ∀ᶠ j in l, ∀ i ≤ n, length (p i) (P j i) ≤ ε := by
  simp only [← mem_vertices]
  apply (Finset.eventually_all _).mpr
  intro i hi
  filter_upwards [Metric.tendsto_nhds.mp (h i (mem_vertices.mp hi)) _ (half_pos pos)] with j hj
  rw [length_symmetric]
  exact length_of_close pos hj

/-- The convergence used in Section 6.1. Only the finitely many corner
positions have to converge. The limit may identify additional points. -/
theorem disk_uniform_limit (H : Boundary K n) {ι : Type*} {l : Filter ι} {P : ι → Config}
    (h : ∀ i ≤ n, Tendsto (fun j => P j i) l (𝓝 (p i))) :
    TendstoUniformly (fun j xy => diskDist K n (P j) xy.1 xy.2)
      (fun xy : Point K × Point K => diskDist K n p xy.1 xy.2) l := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε pos
  obtain ⟨δ,hδ,small⟩ := delta_exists K.card pos
  filter_upwards [vertices_close h hδ] with j hj xy
  exact (Real.dist_eq _ _).trans_lt ((section_5_1_eps H hj xy.1 xy.2).trans_lt small)

theorem quotient_uniform_limit (H : Boundary K n) {ι : Type*} {l : Filter ι} {P : ι → Config}
    (h : ∀ i ≤ n, Tendsto (fun j => P j i) l (𝓝 (p i))) :
    TendstoUniformly
      (fun j xy => dist (H.project (P j) xy.1) (H.project (P j) xy.2))
      (fun xy : Point K × Point K => dist (H.project p xy.1) (H.project p xy.2)) l :=
  disk_uniform_limit H h

end UltrametricPotentials.Moments.Collapse
