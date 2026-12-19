import TriangleGeometry

/-!
# A common barycentric map

The map depends only on the three developed points and their labels.
It is affine on the plane and takes probability values on the closed face.
Its formula is independent of the cut, the other labels, and the ultrametric.
-/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Tight

open Finset

variable {n : ℕ} {b : Table n} {A B C : Corner n} {g : Weights n}

def beta (A B C : Corner n) (x : Plane) : ℝ :=
  orient A.pt x C.pt / orient A.pt B.pt C.pt

def gamma (A B C : Corner n) (x : Plane) : ℝ :=
  orient A.pt B.pt x / orient A.pt B.pt C.pt

def barycentric (A B C : Corner n) : Coordinates n :=
  fun x => mix A B C (beta A B C x) (gamma A B C x)

/-- The two determinant ratios are the inverse of the affine parameterization. -/
theorem coeff_place (h : orient A.pt B.pt C.pt ≠ 0) (s t : ℝ) :
    beta A B C (place A B C s t) = s ∧ gamma A B C (place A B C s t) = t := by
  constructor <;> apply (div_eq_iff h).mpr <;> simp only [orient, place] <;> ring

theorem place_coeff (h : orient A.pt B.pt C.pt ≠ 0) (x : Plane) :
    place A B C (beta A B C x) (gamma A B C x) = x := by
  apply Prod.ext <;> simp only [place, beta, gamma] <;> field_simp <;>
    unfold orient <;> ring

theorem barycentric_place (h : orient A.pt B.pt C.pt ≠ 0) (s t : ℝ) :
    barycentric A B C (place A B C s t) = mix A B C s t := by
  obtain ⟨p, q⟩ := coeff_place h s t
  rw [barycentric, p, q]

theorem barycentric_affine (A B C : Corner n) (x y : Plane) (t : ℝ) (l : Fin n) :
    barycentric A B C (interpolate x y t) l =
    (1 - t) * barycentric A B C x l + t * barycentric A B C y l := by
  have hb : beta A B C (interpolate x y t) =
      (1 - t) * beta A B C x + t * beta A B C y := by
    simp only [beta, orient, interpolate]
    ring
  have hc : gamma A B C (interpolate x y t) =
      (1 - t) * gamma A B C x + t * gamma A B C y := by
    simp only [gamma, orient, interpolate]
    ring
  simp only [barycentric, mix, hb, hc]
  ring

theorem barycentric_vertices (h : orient A.pt B.pt C.pt ≠ 0) :
    barycentric A B C A.pt = vertex A.idx ∧
    barycentric A B C B.pt = vertex B.idx ∧
    barycentric A B C C.pt = vertex C.idx := by
  have pa : place A B C 0 0 = A.pt := by simp [place]
  have pb : place A B C 1 0 = B.pt := by simp [place]
  have pc : place A B C 0 1 = C.pt := by simp [place]
  have a := barycentric_place h 0 0
  have d := barycentric_place h 1 0
  have c := barycentric_place h 0 1
  rw [pa] at a
  rw [pb] at d
  rw [pc] at c
  refine ⟨a.trans ?_, d.trans ?_, c.trans ?_⟩ <;> funext i <;> simp [mix]

/-- This is the full vector interpolation requirement along a side. -/
def Trace (φ : Coordinates n) (A B : Corner n) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ l,
    φ (interpolate A.pt B.pt t) l = (1 - t) * vertex A.idx l + t * vertex B.idx l

theorem barycentric_edges (h : orient A.pt B.pt C.pt ≠ 0) :
    Trace (barycentric A B C) A B ∧ Trace (barycentric A B C) A C ∧
    Trace (barycentric A B C) B C := by
  obtain ⟨a, d, c⟩ := barycentric_vertices h
  refine ⟨?_, ?_, ?_⟩
  · intro t _ _ l
    rw [barycentric_affine, a, d]
  · intro t _ _ l
    rw [barycentric_affine, a, c]
  · intro t _ _ l
    rw [barycentric_affine, d, c]

theorem sum_vertex (i : Fin n) : ∑ l, vertex i l = 1 := by
  simp [vertex]

theorem barycentric_sum (A B C : Corner n) (x : Plane) :
    ∑ i, barycentric A B C x i = 1 := by
  simp only [barycentric, mix, sum_add_distrib, ← mul_sum, sum_vertex]
  ring

theorem vertex_nonneg (i l : Fin n) : 0 ≤ vertex i l := by
  unfold vertex
  split <;> norm_num

theorem barycentric_nonneg (h : orient A.pt B.pt C.pt ≠ 0)
    {x : Plane} (hx : inTriangle A B C x) (l : Fin n) : 0 ≤ barycentric A B C x l := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx
  rw [barycentric_place h, mix]
  exact add_nonneg (add_nonneg (mul_nonneg (by linarith) (vertex_nonneg _ _))
    (mul_nonneg hs (vertex_nonneg _ _))) (mul_nonneg ht (vertex_nonneg _ _))

/-- Coordinates of all labels absent from this face are identically zero. -/
theorem barycentric_support (x : Plane) {l : Fin n}
    (ha : l ≠ A.idx) (hb : l ≠ B.idx) (hc : l ≠ C.idx) :
    barycentric A B C x l = 0 := by
  simp [barycentric, mix, vertex, ha, hb, hc]

/-- The scalar estimate for any compatible data, on the entire affine plane. -/
theorem Face.compatible_bound (f : Face b A B C) (u : PositiveUltra b)
    (hg : Compatible b g) (x y : Plane) :
    3 * (pairing g (barycentric A B C x) - pairing g (barycentric A B C y)) ^ 2 ≤
    4 * distSq x y := by
  have h := f.parametric_bound u hg (beta A B C x) (gamma A B C x)
    (beta A B C y) (gamma A B C y)
  rw [place_coeff (f.nondegenerate u) x, place_coeff (f.nondegenerate u) y] at h
  exact h

/-- All cuts of Fin n are included, even those involving labels off the face. -/
theorem Face.cut_bound (f : Face b A B C) (u : PositiveUltra b) (D : Cut n) (x y : Plane) :
    3 * (potential b (barycentric A B C) D x - potential b (barycentric A B C) D y) ^ 2 ≤
    4 * distSq x y :=
  f.compatible_bound u (signed_compatible u D) x y

theorem Face.norm_bound (f : Face b A B C) (hn : 2 ≤ n) (u : PositiveUltra b)
    {r : ℝ} (hr : 0 ≤ r) (he : r ^ 2 = 3) (x y : Plane) :
    cutNorm b (barycentric A B C x - barycentric A B C y) ≤ 2 / r * euclidean x y :=
  (simultaneous_iff_norm hn b (barycentric A B C) (2 / r)).mp
    (fun D v w => (cut_bound_iff _ _ _ hr he).mp (f.cut_bound u D v w)) x y

end UltrametricPotentials.Tight
