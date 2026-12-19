import LineValues
import BinaryMaps

/-! Equality of cut-norm and Euclidean distances on every consecutive
gap, followed by the finite closed cover argument from E5. -/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Collinear
open Delaunay EligibleGraph Hull Finset
open Moments.Flip
open scoped Classical

variable {n : ℕ} {p : Sites n} {b : Table n} {φ : Coordinates n}
  {i j k l : Fin n} {x y z : Plane} {s t r : ℝ}

theorem segment_closed (x y : Plane) : IsClosed (segment ℝ x y) := by
  have e : segment ℝ x y = interpolate x y '' Set.Icc (0:ℝ) 1 :=
    Set.ext fun _ => mem_segment_iff
  rw [e]
  exact (isCompact_Icc.image (continuous_parameter x y)).isClosed

theorem interval_isometry (hn : 2 ≤ n) (hp : Function.Injective p)
    (hb : IsBottleneck p b) (e : Eligible p b i j)
    (a : x ∈ segment ℝ (p i) (p j)) (d : y ∈ segment ℝ (p i) (p j)) :
    cutNorm b (affine p b x - affine p b y) = euclidean x y := by
  let A : Tight.Corner n := ⟨p i,i⟩
  let B : Tight.Corner n := ⟨p j,j⟩
  have edge : Tight.Edge b A B := ⟨hb.positive hp e.1,e.2⟩
  have tr : Tight.Trace (affine p b) A B := by
    intro t l g k
    exact congrFun (affine_trace hp hb e (show t ∈ Set.Icc (0:ℝ) 1 from ⟨l,g⟩)) k
  obtain ⟨s,hs,rfl⟩ := mem_segment_iff.mp a
  obtain ⟨t,ht,rfl⟩ := mem_segment_iff.mp d
  exact tr.isometry hn (hb.toUltra hp) edge hs.1 hs.2 ht.1 ht.2

theorem hull_nonexpanding (hn : 2 ≤ n) (hp : Function.Injective p)
    (h : ¬ Spans p) (hb : IsBottleneck p b) (hx : x ∈ region p) (hy : y ∈ region p) :
    cutNorm b (affine p b x - affine p b y) ≤ euclidean x y := by
  let E := {q : Fin n × Fin n // Eligible p b q.1 q.2}
  let cells : E → Set Plane := fun q => segment ℝ (p q.val.1) (p q.val.2)
  have cv (z : Plane) (m : z ∈ segment ℝ x y) : ∃ e, z ∈ cells e := by
    obtain ⟨i,j,e,w⟩ := eligible_cover hn hp h hb (between hx hy m)
    exact ⟨⟨(i,j),e⟩,w⟩
  have bound (q : E) (u v : Plane) (a : u ∈ cells q) (d : v ∈ cells q) :
      cutNorm b (affine p b u - affine p b v) ≤ 1 * euclidean u v := by
    rw [one_mul]
    exact (interval_isometry hn hp hb q.property a d).le
  simpa only [one_mul] using
    segment_bound hn b (affine p b) 1 cells (fun _ => segment_closed _ _) cv bound

theorem on_hull (hn : 2 ≤ n) (hp : Function.Injective p)
    (h : ¬ Spans p) (hb : IsBottleneck p b) : OnHull p b (affine p b) where
  nonneg _ hx := (affine_value hn hp h hb hx).probability.1
  total _ hx := (affine_value hn hp h hb hx).probability.2
  site i := (affine_value hn hp h hb (site_mem p i)).at_site hp hb
  trace _ _ e _ ht := affine_trace hp hb e ht
  bound x hx y hy := (hull_nonexpanding hn hp h hb hx hy).trans
    (le_mul_of_one_le_left (euclidean_spec x y).1 TwoLabel.one_le_K)

/-- Once all eligible traces are required, the entire collinear hull
map is determined. No uniqueness outside the hull is claimed. -/
theorem hull_unique (hn : 2 ≤ n) (hp : Function.Injective p)
    (h : ¬ Spans p) (hb : IsBottleneck p b) (q : OnHull p b φ) :
    Set.EqOn φ (affine p b) (region p) := by
  intro x hx
  obtain ⟨i,j,e,w⟩ := eligible_cover hn hp h hb hx
  obtain ⟨t,ht,rfl⟩ := mem_segment_iff.mp w
  exact (q.trace i j e t ht).trans (affine_trace hp hb e ht).symm

end UltrametricPotentials.Collinear
