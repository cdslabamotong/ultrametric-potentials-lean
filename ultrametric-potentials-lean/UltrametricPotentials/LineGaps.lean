import ProjectionExtension

/-! Consecutive sites on the line. The parameter on a line through
two sites works in either orientation, including for a vertical line. -/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Collinear
open Delaunay EligibleGraph Hull Finset
open Moments.Flip
open scoped Classical

variable {n : ℕ} {p : Sites n} {b : Table n} {φ : Coordinates n}
  {i j k l : Fin n} {x y z : Plane} {s t r : ℝ}

def Gap (p : Sites n) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∀ k, p k ∉ openSegment ℝ (p i) (p j)

theorem flat (h : ¬ Spans p) (i j k : Fin n) : Moments.area (p i) (p j) (p k) = 0 :=
  by_contra fun ne => h ⟨i,j,k,ne⟩

theorem scale_distance (x y : Plane) (s t : ℝ) :
    distSq (interpolate x y s) (interpolate x y t) = (t-s)^2 * distSq x y := by
  simp only [interpolate,distSq]
  ring

theorem parameter_inj (ne : x ≠ y) : Function.Injective (interpolate x y) := by
  intro s t eq
  have h := scale_distance x y s t
  rw [eq] at h
  have z : (t-s)^2 * distSq x y = 0 := by rw [← h]; simp [distSq]
  have d := (mul_eq_zero.mp z).resolve_right (EligibleGraph.distSq_pos ne).ne'
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp d)).symm

theorem axis (hp : Function.Injective p) (h : ¬ Spans p) (ne : i ≠ j) :
    ∃ f : Fin n → ℝ, f i = 0 ∧ f j = 1 ∧
      ∀ k, p k = interpolate (p i) (p j) (f k) := by
  have d (k : Fin n) : ∃ t, p k = interpolate (p i) (p j) t :=
    Moments.Reduce.line_param (hp.ne ne) (flat h i j k)
  choose f m using d
  have inj := parameter_inj (hp.ne ne)
  exact ⟨f,inj ((m i).symm.trans (by simp [interpolate])),
    inj ((m j).symm.trans (by simp [interpolate])),m⟩

/-- Cutting immediately after i shows that the gap ij is shortest
among all pairs crossing that cut. -/
theorem Gap.eligible (g : Gap p i j) (hp : Function.Injective p)
    (h : ¬ Spans p) (hb : IsBottleneck p b) : Eligible p b i j := by
  obtain ⟨f,a,d,m⟩ := axis hp h g.1
  apply (light_iff hb).mp
  refine ⟨fun k => f k ≤ 0,a.le,not_le.mpr (by rw [d]; norm_num),?_⟩
  intro u v hu hv
  have one : 1 ≤ f v := le_of_not_gt fun lt =>
    g.2 v (mem_open_iff.mpr ⟨f v,⟨lt_of_not_ge hv,lt⟩,(m v).symm⟩)
  have span : 1 ≤ f v - f u := by linarith only [one,hu]
  have sq : 1 ≤ (f v - f u)^2 := by nlinarith only [span]
  calc
    distSq (p i) (p j) ≤ (f v - f u)^2 * distSq (p i) (p j) :=
      le_mul_of_one_le_left (distSq_nonneg _ _) sq
    _ = distSq (p u) (p v) := by rw [← scale_distance,← m u,← m v]

theorem eligible_iff_gap (hp : Function.Injective p) (h : ¬ Spans p) (hb : IsBottleneck p b) :
    Eligible p b i j ↔ Gap p i j :=
  ⟨fun e => ⟨e.1,(task_E1 hp hb).no_site e⟩,fun g => g.eligible hp h hb⟩

theorem gap_length (g : Gap p i j) (hp : Function.Injective p)
    (h : ¬ Spans p) (hb : IsBottleneck p b) : euclidean (p i) (p j) = b i j :=
  ((eligible_iff_length hb).mp (g.eligible hp h hb)).2

end UltrametricPotentials.Collinear
