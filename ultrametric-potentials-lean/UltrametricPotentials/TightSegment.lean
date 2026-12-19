import TightTriangle

/-!
# Segment estimate and exact lengths

The cut norm preserves the distance between any two simplex vertices.
As a consequence the prescribed trace on a tight segment is an isometry.
This includes all three sides of a tight triangle.
-/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials
open Finset

variable {n : ℕ} {b : Table n} {i j : Fin n}

/-- At any two distinct labels a cut realizing their full separation is
obtained from the strict ball at that separation. -/
theorem separating_cut (u : PositiveUltra b) (hne : i ≠ j) :
    ∃ D : Cut n, signed b D i - signed b D j = b i j := by
  let S := univ.filter (fun k => b i k < b i j)
  have mem (k : Fin n) : k ∈ S ↔ b i k < b i j := by simp [S]
  have hi := (mem i).mpr ((u.diag i).trans_lt (u.pos hne))
  have hj : j ∉ S := fun h => lt_irrefl _ ((mem j).mp h)
  have hs : S.Nonempty := ⟨i, hi⟩
  have ho : Sᶜ.Nonempty := ⟨j, mem_compl.mpr hj⟩
  have left : nearest b i Sᶜ ho = b i j := by
    obtain ⟨k, hk, ek⟩ := nearest_mem b i ho
    apply le_antisymm (nearest_le b i ho (mem_compl.mpr hj))
    rw [← ek]
    exact le_of_not_gt (fun h => (mem_compl.mp hk) ((mem k).mpr h))
  have right : nearest b j S hs = b i j := by
    obtain ⟨k, hk, ek⟩ := nearest_mem b j hs
    rw [← ek, u.symm j k, u.far ((mem k).mp hk)]
  let D : Cut n := ⟨S, hs, ho⟩
  refine ⟨D, ?_⟩
  rw [signed_in b (D := D) hi, signed_out b (D := D) hj]
  change nearest b i Sᶜ ho / 2 - -nearest b j S hs / 2 = b i j
  rw [left, right]
  ring

theorem pair_vertices (g : Weights n) (i j : Fin n) :
    pairing g (vertex i - vertex j) = g i - g j := by
  have h (k : Fin n) : ∑ l, g l * vertex k l = g k := by
    simpa using Tight.pair_vertex g k 1
  simp only [pairing, Pi.sub_apply, mul_sub, sum_sub_distrib, h]

theorem cutNorm_vertices (hn : 2 ≤ n) (u : PositiveUltra b) (i j : Fin n) :
    cutNorm b (vertex i - vertex j) = b i j := by
  apply le_antisymm
  · obtain ⟨D, e⟩ := (cutNorm_max hn b (vertex i - vertex j)).1
    change |pairing (signed b D) (vertex i - vertex j)| = _ at e
    rw [← e, pair_vertices]
    exact signed_segment_bound u D i j
  · by_cases h : i = j
    · rw [h, u.diag]
      exact cutNorm_nonneg hn _ _
    · obtain ⟨D, hd⟩ := separating_cut u h
      have lower := le_cutNorm hn b (vertex i - vertex j) D
      rw [pair_vertices, hd, abs_of_nonneg (u.nonneg i j)] at lower
      exact lower

namespace Tight

variable {A B : Corner n} {φ : Coordinates n}

theorem Trace.isometry (ht : Trace φ A B) (hn : 2 ≤ n) (u : PositiveUltra b)
    (h : Edge b A B) {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    cutNorm b (φ (interpolate A.pt B.pt s) - φ (interpolate A.pt B.pt t)) =
      euclidean (interpolate A.pt B.pt s) (interpolate A.pt B.pt t) := by
  have eq : φ (interpolate A.pt B.pt s) - φ (interpolate A.pt B.pt t) =
      (t - s) • (vertex A.idx - vertex B.idx) := by
    funext i
    rw [Pi.sub_apply, ht s hs hs', ht t ht₀ ht₁, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    ring
  rw [eq, cutNorm_homogeneous hn, cutNorm_vertices hn u]
  obtain ⟨he, hd⟩ := euclidean_spec (interpolate A.pt B.pt s) (interpolate A.pt B.pt t)
  apply (sq_eq_sq₀ (mul_nonneg (abs_nonneg _) h.1.le) he).mp
  rw [mul_pow, sq_abs, hd, ← h.2]
  simp only [interpolate, distSq]
  ring

end Tight
end UltrametricPotentials
