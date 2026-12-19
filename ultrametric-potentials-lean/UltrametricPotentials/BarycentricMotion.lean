import CellWalk
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Vary
open Intrinsic Perturb Filter Topology Finset
open scoped Classical
variable {X : Type*} [MetricSpace X] {n i j : ℕ}
  {D E U : X → Plane} {C : Finset X} {F : Finset (Set X)} {v : ℕ → X}
  {T : Triangulation (D ∘ v) n} {a b c : X} {s r : ℝ}

variable {p u : Config} {q : ℝ → Config}

/-- Compatible barycentric data of the fixed triangular realization. -/
structure Coordinates (D : X → Plane) (v : ℕ → X) (n : ℕ) where
  weights : X → Node
  mark : ∀ i ≤ n, weights (v i) = corner i
  nonneg : ∀ x, ∀ i ≤ n, 0 ≤ weights x i
  unit : ∀ x, ∑ i ∈ vertices n, weights x i = 1
  develop : ∀ x, position (D ∘ v) n (weights x) = D x

namespace Coordinates
variable (B : Coordinates D v n)
def warp (p : Config) (x : X) := position p n (B.weights x)
def table (F : Finset (Set X)) (p : Config) (i j : ℕ) :=
  travel F (B.warp p) (v i) (v j)

omit [MetricSpace X] in
theorem vertex (p : Config) (hi : i ≤ n) : B.warp p (v i) = p i := by
  rw [warp,B.mark _ hi,position_corner p hi]

omit [MetricSpace X] in
theorem jet (h : Jet q (D ∘ v) u) (x : X) :
    Vel (fun t => B.warp (q t) x) (D x) (B.warp u x) := by
  rw [← B.develop x]
  constructor
  · exact Rate.sum (vertices n) fun i _ => (h i).1.scale (B.weights x i)
  · exact Rate.sum (vertices n) fun i _ => (h i).2.scale (B.weights x i)

omit [MetricSpace X] in
theorem mean_bound (x : X) (f g : ℕ → ℝ) (ε : ℝ) (h : ∀ i ≤ n, |f i-g i| ≤ ε) :
    |(∑ i ∈ vertices n, B.weights x i*f i) - ∑ i ∈ vertices n, B.weights x i*g i| ≤ ε := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ vertices n, B.weights x i*ε := by
      apply sum_le_sum
      intro i hi
      have nn := B.nonneg x i (mem_vertices.mp hi)
      rw [← mul_sub,abs_mul,abs_of_nonneg nn]
      exact mul_le_mul_of_nonneg_left (h i (mem_vertices.mp hi)) nn
    _ = ε := by rw [← sum_mul,B.unit,one_mul]

omit [MetricSpace X] in
theorem close (h : Jet q (D ∘ v) u) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, length (B.warp (q t) x) (D x) ≤ 2*ε := by
  have all : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i ≤ n,
      |(q t i).1 - (D (v i)).1| ≤ ε ∧ |(q t i).2 - (D (v i)).2| ≤ ε := by
    apply eventually_bounded n (fun i t =>
      |(q t i).1 - (D (v i)).1| ≤ ε ∧ |(q t i).2 - (D (v i)).2| ≤ ε)
    intro i _
    have cx := (h i).1.cont
    have cy := (h i).2.cont
    have ax := cx.tendsto.eventually (Metric.ball_mem_nhds _ pos)
    have ay := cy.tendsto.eventually (Metric.ball_mem_nhds _ pos)
    filter_upwards [ax,ay] with t tx ty
    simp only [Metric.mem_ball,Real.dist_eq,h.start,Function.comp_apply] at tx ty
    exact ⟨tx.le,ty.le⟩
  filter_upwards [all] with t ht x
  have l := B.mean_bound x (fun i => (q t i).1) (fun i => (D (v i)).1) ε (fun i hi => (ht i hi).1)
  have r := B.mean_bound x (fun i => (q t i).2) (fun i => (D (v i)).2) ε (fun i hi => (ht i hi).2)
  have sx := (sq_le_sq₀ (abs_nonneg _) pos.le).mpr l
  have sy := (sq_le_sq₀ (abs_nonneg _) pos.le).mpr r
  rw [sq_abs] at sx sy
  rw [← B.develop x,length,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  simp only [distSq,position,warp,Function.comp_apply]
  nlinarith only [sx,sy,sq_nonneg ε]

theorem lower (M : Indexed D C F v T) (h : Jet q (D ∘ v) u) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ i j, dist (v i) (v j) - F.card*(4*ε) ≤ B.table F (q t) i j := by
  filter_upwards [B.close h pos] with t ht i j
  apply travel_lower M.disk.mesh.tree (by positivity)
  intro W hw a ha b hb
  have eq : length (D a) (D b) = dist a b := by
    rw [length,show distSq _ _ = dist a b ^ 2 from (M.disk.cell W hw).1 a ha b hb,
      Real.sqrt_sq dist_nonneg]
  let E := B.warp (q t)
  have f := ht a
  rw [length_symmetric] at f
  linarith only [eq,triangle_length (D a) (E a) (D b),triangle_length (E a) (E b) (D b),f,ht b]

theorem preserve (M : Indexed D C F v T) (h : Jet q (D ∘ v) u) {d : Moments.Table}
    (slack : Slack n d (corners v)) : ∀ᶠ t in 𝓝 (0:ℝ), Slack n d (B.table F (q t)) := by
  let P := fun i j t => i < j → ¬ IsSide n i j → d i j < B.table F (q t) i j
  have all : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i ≤ n, ∀ j ≤ n, P i j t := by
    apply eventually_bounded n (fun i t => ∀ j ≤ n, P i j t)
    intro i _
    apply eventually_bounded n (P i)
    intro j hj
    by_cases good : i < j ∧ ¬ IsSide n i j
    · have gap : d i j < dist (v i) (v j) := slack i j good.1 hj good.2
      let ε := (dist (v i) (v j)-d i j)/(4*((F.card:ℝ)+1))
      have epos : 0 < ε := div_pos (sub_pos.mpr gap) (by positivity)
      have eq : ε * (4*((F.card:ℝ)+1)) = dist (v i) (v j)-d i j :=
        div_mul_cancel₀ _ (by positivity)
      filter_upwards [B.lower M h epos] with t ht _ _
      linarith only [ht i j,epos,eq]
    exact Eventually.of_forall fun _ lt ne => (good ⟨lt,ne⟩).elim
  exact all.mono (fun _ z i j lt hj => z i (lt.le.trans hj) j hj lt)

end Coordinates

end UltrametricPotentials.Moments.Vary
