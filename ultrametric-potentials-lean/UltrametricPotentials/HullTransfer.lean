import HullGluing

/-! A conditional interface for the last step in Section 6.4. A
nonexpanding retraction transports the verified hull specification to
the exact IsExtension specification. No projection existence assumption
is needed by the gluing theorem. -/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Hull
open Delaunay Dual Assembly Finset
open scoped Classical
open Moments.Reduce Moments.Flip Moments.Collapse Moments.Present
open Moments.Perturb Moments.Vary
variable {n : ℕ} {p : Sites n} {b : Table n} {F : Finset (Set (Fin n))}
  {A B C : Face F} {i j k : Fin n} {U : Finset (Face F)}
  {s t : ℕ} {r : ℝ} {x y z : Plane} {I J : Finset ℕ} {v w : Node}

structure Retraction (p : Sites n) (R : Plane → Plane) : Prop where
  into : ∀ x, R x ∈ region p
  fixes : ∀ x ∈ region p, R x = x
  short : ∀ x y, distSq (R x) (R y) ≤ distSq x y

theorem OnHull.extend {φ : Coordinates n} {R : Plane → Plane}
    (h : OnHull p b φ) (hn : 2 ≤ n) (u : PositiveUltra b) (q : Retraction p R) :
    IsExtension p b (φ ∘ R) := by
  refine ⟨?_,fun x => h.nonneg _ (q.into x),fun x => h.total _ (q.into x),?_,?_,?_⟩
  · intro x i ε ep
    obtain ⟨δ,dp,d⟩ := h.modulus hn u ε ep
    exact ⟨δ,dp,fun y m => d _ (q.into x) _ (q.into y) ((q.short x y).trans_lt m) i⟩
  · intro i k
    rw [Function.comp_apply,q.fixes _ (site_mem p i),h.site]
  · intro i j e t l r k
    rw [Function.comp_apply,q.fixes _ (edge_mem p i j ⟨l,r⟩),h.trace i j e t ⟨l,r⟩]
    rfl
  intro D x y
  exact (h.cut_bound hn D (q.into x) (q.into y)).trans
    (mul_le_mul_of_nonneg_left (q.short x y) (by norm_num))

theorem noncollinear_of_retraction (hp : Function.Injective p) (sp : Spans p)
    {R : Plane → Plane} (q : Retraction p R) :
    ∃ b, IsBottleneck p b ∧ ∃ φ, IsExtension p b φ := by
  obtain ⟨b,hb,φ,h,_,_⟩ := noncollinear_hull hp sp
  exact ⟨b,hb,φ ∘ R,h.extend (span_size sp) (hb.toUltra hp) q⟩

end UltrametricPotentials.Hull
