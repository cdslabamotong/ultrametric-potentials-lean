import TriangleMap

/-!
# The tight triangle estimate

The proof is local to one face. The simplex constraints hold throughout
the closed triangle. The affine continuation satisfies the same Lipschitz
bound on the plane, with no claim of nonnegativity outside the face.
-/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials
open Finset

variable {n : ℕ} {b : Table n}

/-- The separation bound from Section 2 turns a norm estimate into continuity
of every coordinate in the precise sense used by Theorem11.lean. -/
theorem continuous_of_norm_bound {φ : Coordinates n} (hn : 2 ≤ n) (u : PositiveUltra b)
    (total : ∀ x, ∑ i, φ x i = 1) {K : ℝ} (hK : 0 < K)
    (lip : ∀ x y, cutNorm b (φ x - φ y) ≤ K * euclidean x y) :
    ContinuousCoordinates φ := by
  intro x i ε hε
  have hs : 0 < separation b / 2 := div_pos (separation_pos hn u) (by norm_num)
  let δ := (separation b / 2 * ε) / K
  have hd : 0 < δ := div_pos (mul_pos hs hε) hK
  refine ⟨δ, hd, ?_⟩
  intro y hy
  obtain ⟨he, heq⟩ := euclidean_spec x y
  have dist : euclidean x y < δ := (sq_lt_sq₀ he hd.le).mp (heq.trans_lt hy)
  have small : K * euclidean x y < separation b / 2 * ε := by
    rw [mul_comm]
    exact (lt_div_iff₀ hK).mp dist
  have coord : |φ y i - φ x i| ≤ ∑ j, |(φ x - φ y) j| := by
    rw [abs_sub_comm]
    exact single_le_sum (f := fun j => |(φ x - φ y) j|) (fun _ _ => abs_nonneg _) (mem_univ i)
  have upper := (cutNorm_lower hn u (difference_zero_sum total x y)).trans (lip x y)
  exact lt_of_mul_lt_mul_left
    ((mul_le_mul_of_nonneg_left coord hs.le).trans_lt (upper.trans_lt small)) hs.le

namespace Tight

variable {A B C : Corner n}

theorem Face.two_le (f : Face b A B C) (u : PositiveUltra b) : 2 ≤ n := by
  have ne : A.idx ≠ B.idx := by
    intro h
    have p := f.1.1
    rw [h, u.diag] at p
    exact lt_irrefl _ p
  have h : 1 < (univ : Finset (Fin n)).card :=
    one_lt_card.mpr ⟨_, mem_univ _, _, mem_univ _, ne⟩
  rw [card_fin] at h
  exact h

/-- A single map, with the quantifiers over cuts inside its specification. -/
structure IsTriangleMap (b : Table n) (A B C : Corner n) (φ : Coordinates n) : Prop where
  continuous : ContinuousCoordinates φ
  nonneg : ∀ x, inTriangle A B C x → ∀ i, 0 ≤ φ x i
  sum_one : ∀ x, ∑ i, φ x i = 1
  vertices : φ A.pt = vertex A.idx ∧ φ B.pt = vertex B.idx ∧ φ C.pt = vertex C.idx
  sides : Trace φ A B ∧ Trace φ A C ∧ Trace φ B C
  affine : ∀ (x y : Plane) (t : ℝ) (i : Fin n),
    φ (interpolate x y t) i = (1 - t) * φ x i + t * φ y i
  support : ∀ x i, i ≠ A.idx → i ≠ B.idx → i ≠ C.idx → φ x i = 0
  cuts : ∀ (D : Cut n) (x y : Plane),
    3 * (potential b φ D x - potential b φ D y) ^ 2 ≤ 4 * distSq x y
  norm : ∀ r : ℝ, 0 ≤ r → r ^ 2 = 3 → ∀ x y : Plane,
    cutNorm b (φ x - φ y) ≤ 2 / r * euclidean x y

/-- Draft 2, Section 3. The explicitly given barycentric map works on every
positive tight triangle. No base order, orientation or cut is preselected. -/
theorem tight_triangle (u : PositiveUltra b) (f : Face b A B C) :
    IsTriangleMap b A B C (barycentric A B C) := by
  have h := f.nondegenerate u
  have hn := f.two_le u
  obtain ⟨r, hr, he⟩ := nonnegative_root 3 (by norm_num)
  have hr' : 0 < r := by
    apply lt_of_le_of_ne hr
    intro e
    rw [← e] at he
    norm_num at he
  exact {
    continuous := continuous_of_norm_bound hn u (barycentric_sum A B C)
      (div_pos (by norm_num : (0 : ℝ) < 2) hr') (f.norm_bound hn u hr he)
    nonneg := fun _ hx i => barycentric_nonneg h hx i
    sum_one := barycentric_sum A B C
    vertices := barycentric_vertices h
    sides := barycentric_edges h
    affine := barycentric_affine A B C
    support := fun x _ ha hb hc => barycentric_support x ha hb hc
    cuts := f.cut_bound u
    norm := fun _ hr he => f.norm_bound hn u hr he }

/-- Explicit existential version of the triangle case of the disk problem. -/
theorem exists_triangle_map (u : PositiveUltra b) (f : Face b A B C) :
    ∃ φ : Coordinates n, IsTriangleMap b A B C φ :=
  ⟨barycentric A B C, tight_triangle u f⟩

/-- Specialization to the bottleneck table for a placement of distinct sites. -/
theorem bottleneck_triangle {p : Sites n} (hp : Function.Injective p)
    (hb : IsBottleneck p b) (f : Face b A B C) :
    IsTriangleMap b A B C (barycentric A B C) :=
  tight_triangle (hb.toUltra hp) f

end Tight
end UltrametricPotentials
