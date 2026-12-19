import LineBounds

/-! A single probability map on the entire plane with constant one
in the collinear case. The extension is constant along each fiber of
the nearest-point projection onto the segment hull. -/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Collinear
open Delaunay EligibleGraph Hull Finset
open Moments.Flip
open scoped Classical

variable {n : ℕ} {p : Sites n} {b : Table n} {φ : Coordinates n}
  {i j k l : Fin n} {x y z : Plane} {s t r : ℝ}

def extend (p : Sites n) (b : Table n) (hn : 2 ≤ n) : Coordinates n :=
  affine p b ∘ projectHull p (by omega)

theorem full_extension (hn : 2 ≤ n) (hp : Function.Injective p)
    (h : ¬ Spans p) (hb : IsBottleneck p b) : IsExtension p b (extend p b hn) :=
  ((on_hull hn hp h hb).via_projection hn hp hb).1

theorem agrees (hn : 2 ≤ n) (hp : Function.Injective p)
    (h : ¬ Spans p) (hb : IsBottleneck p b) :
    Set.EqOn (extend p b hn) (affine p b) (region p) :=
  ((on_hull hn hp h hb).via_projection hn hp hb).2

theorem gap_interpolation (hn : 2 ≤ n) (hp : Function.Injective p)
    (h : ¬ Spans p) (hb : IsBottleneck p b) (g : Gap p i j) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    extend p b hn (interpolate (p i) (p j) t) = lineWeights i j t := by
  rw [agrees hn hp h hb (edge_mem p i j ht)]
  exact affine_trace hp hb (g.eligible hp h hb) ht

theorem plane_nonexpanding (hn : 2 ≤ n) (hp : Function.Injective p)
    (h : ¬ Spans p) (hb : IsBottleneck p b) (x y : Plane) :
    cutNorm b (extend p b hn x - extend p b hn y) ≤ euclidean x y := by
  have q := hull_retraction p (show 0 < n by omega)
  exact (hull_nonexpanding hn hp h hb (q.into x) (q.into y)).trans
    (euclidean_le_iff.mpr (q.short x y))

theorem simultaneous (hn : 2 ≤ n) (hp : Function.Injective p)
    (h : ¬ Spans p) (hb : IsBottleneck p b) (D : Cut n) (x y : Plane) :
    |potential b (extend p b hn) D x - potential b (extend p b hn) D y| ≤ euclidean x y := by
  rw [potential_difference]
  exact (le_cutNorm hn b _ D).trans (plane_nonexpanding hn hp h hb x y)

/-- Constant one is attained on a gap by one of the signed cuts. -/
theorem gap_saturation (hn : 2 ≤ n) (hp : Function.Injective p)
    (h : ¬ Spans p) (hb : IsBottleneck p b) (g : Gap p i j) :
    ∃ D : Cut n, ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
      |potential b (extend p b hn) D (interpolate (p i) (p j) s) -
       potential b (extend p b hn) D (interpolate (p i) (p j) t)| =
      euclidean (interpolate (p i) (p j) s) (interpolate (p i) (p j) t) := by
  obtain ⟨D,q⟩ := separating_cut (hb.toUltra hp) g.1
  have u := full_extension hn hp h hb
  have e := g.eligible hp h hb
  refine ⟨D,?_⟩
  intro s hs t ht
  have val (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
      potential b (extend p b hn) D (interpolate (p i) (p j) r) =
        (1-r)*signed b D i + r*signed b D j := by
    exact u.segment_potential D e r hr.1 hr.2
  rw [val s hs,val t ht]
  have eq : (1-s)*signed b D i + s*signed b D j -
      ((1-t)*signed b D i + t*signed b D j) = (t-s)*b i j := by rw [← q]; ring
  rw [eq]
  have hd := euclidean_spec (interpolate (p i) (p j) s) (interpolate (p i) (p j) t)
  apply (sq_eq_sq₀ (abs_nonneg _) hd.1).mp
  rw [sq_abs,mul_pow,hd.2,scale_distance,e.2]

theorem task_E7 : CollinearHull :=
  fun _ hn _ hp h b hb => ⟨affine _ b,on_hull hn hp h hb⟩

end UltrametricPotentials.Collinear
