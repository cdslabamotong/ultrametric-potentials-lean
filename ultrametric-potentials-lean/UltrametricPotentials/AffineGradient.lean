import TightTriangle

/-!
# Exact affine gradient in the original Euclidean coordinates

An increment identity for all pairs of points specifies the gradient of
an affine function uniquely. This verifies the geometric interpretation of
the scalar expression in TriangleGradient.lean independently of the
weighted Cauchy proof of the Lipschitz inequality.
-/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Tight

variable {n : ℕ} {b : Table n} {A B C : Corner n} {g : Weights n}

def slope (x y z : Plane) (p q : ℝ) : Plane :=
  ((p * (z.2 - x.2) - q * (y.2 - x.2)) / orient x y z,
   (q * (y.1 - x.1) - p * (z.1 - x.1)) / orient x y z)

def gradient (A B C : Corner n) (g : Weights n) : Plane :=
  slope A.pt B.pt C.pt (g B.idx - g A.idx) (g C.idx - g A.idx)

def IsAffineGradient (F : Plane → ℝ) (v : Plane) : Prop :=
  ∀ x y : Plane, F x - F y = v.1 * (x.1 - y.1) + v.2 * (x.2 - y.2)

theorem gradient_unique {F : Plane → ℝ} {v w : Plane}
    (hv : IsAffineGradient F v) (hw : IsAffineGradient F w) : v = w := by
  apply Prod.ext
  · simpa using (hv (1,0) (0,0)).symm.trans (hw (1,0) (0,0))
  · simpa using (hv (0,1) (0,0)).symm.trans (hw (0,1) (0,0))

theorem affine_gradient (A B C : Corner n) (g : Weights n) :
    IsAffineGradient (fun x => pairing g (barycentric A B C x)) (gradient A B C g) := by
  intro x y
  simp only [barycentric, pair_mix, gradient, slope, beta, gamma, orient]
  ring

theorem slope_squared (x y z : Plane) (p q : ℝ) :
    (slope x y z p q).1 ^ 2 + (slope x y z p q).2 ^ 2 =
    (distSq x z * p ^ 2 + distSq x y * q ^ 2 -
      (distSq x y + distSq x z - distSq y z) * p * q) / orient x y z ^ 2 := by
  simp only [slope, div_pow, ← add_div]
  congr 1
  unfold distSq
  ring

/-- The exact squared-gradient formula of Draft 2. It applies to any scalar
values on the three labels, before imposing compatibility. -/
theorem gradient_formula (f : Face b A B C) (h : Ordered b A B C) (g : Weights n) :
    (gradient A B C g).1 ^ 2 + (gradient A B C g).2 ^ 2 =
    |g A.idx - g B.idx| ^ 2 / b A.idx B.idx ^ 2 +
    |g C.idx - (g A.idx + g B.idx) / 2| ^ 2 / altSq (b A.idx B.idx) (b A.idx C.idx) := by
  have ha := sq_pos_of_pos f.1.1
  have hh := altitude_pos f.1.1 h.1
  rw [gradient, slope_squared, ordered_area f h, f.1.2, f.2.1.2, f.2.2.2, h.2,
    sq_abs, sq_abs, div_add_div _ _ ha.ne' hh.ne']
  congr 1
  unfold altSq
  ring

theorem ordered_gradient_bound (f : Face b A B C) (h : Ordered b A B C)
    (u : PositiveUltra b) (hg : Compatible b g) :
    (gradient A B C g).1 ^ 2 + (gradient A B C g).2 ^ 2 ≤ (4 / 3 : ℝ) := by
  rw [gradient_formula f h]
  exact gradient_bound u hg f.1.1 h.1 h.2

/-- The same formula for the gradient applies after cyclically reordering a face. -/
theorem gradient_rotate (A B C : Corner n) (g : Weights n) :
    gradient B C A g = gradient A B C g := by
  unfold gradient slope
  rw [orient_rotate A.pt B.pt C.pt]
  apply Prod.ext <;> simp only <;> ring

theorem Face.cut_gradient (f : Face b A B C) (u : PositiveUltra b) (D : Cut n) :
    ∃ v : Plane, IsAffineGradient (potential b (barycentric A B C) D) v ∧
      v.1 ^ 2 + v.2 ^ 2 ≤ (4 / 3 : ℝ) := by
  refine ⟨gradient A B C (signed b D), affine_gradient _ _ _ _, ?_⟩
  have hg := signed_compatible u D
  rcases cyclic_order u A B C with h | h | h
  · exact ordered_gradient_bound f h u hg
  · rw [← gradient_rotate A B C]
    exact ordered_gradient_bound (f.rotate u) h u hg
  · rw [gradient_rotate C A B]
    exact ordered_gradient_bound ((f.rotate u).rotate u) h u hg

end UltrametricPotentials.Tight
