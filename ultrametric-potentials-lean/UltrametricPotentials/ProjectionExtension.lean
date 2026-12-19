import HullProjection

/-!
# Noncollinear case of Theorem 1.1

Composition with the nearest-point projection preserves an arbitrary
hull solution on the hull itself. Combine this with E5 and reduce the
remaining statement to a hull problem on collinear sites. -/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Hull
open Intrinsic
open scoped Classical

variable {S : Set Plane} {x y z a c : Plane} {R : Plane → Plane}
  {n : ℕ} {p : Sites n} {b : Table n} {φ : Coordinates n}

open Delaunay

theorem OnHull.via_projection (h : OnHull p b φ) (hn : 2 ≤ n)
    (hp : Function.Injective p) (hb : IsBottleneck p b) :
    IsExtension p b (φ ∘ projectHull p (by omega)) ∧
      Set.EqOn (φ ∘ projectHull p (by omega)) φ (region p) := by
  have q := hull_retraction p (show 0 < n by omega)
  exact ⟨h.extend hn (hb.toUltra hp) q,fun x m => congrArg φ (q.fixes x m)⟩

/-- Restricting any full solution recovers the cut norm estimate
on the hull. The worst cut is attained. -/
theorem restrict_extension (h : IsExtension p b φ) (hn : 2 ≤ n) : OnHull p b φ := by
  refine ⟨fun x _ => h.nonneg x,fun x _ => h.sum_one x,
    fun i => funext (h.at_site i),fun i j e t ht => funext (h.on_segment i j e t ht.1 ht.2),?_⟩
  intro x _ y _
  obtain ⟨D,d⟩ := (cutNorm_max hn b (φ x - φ y)).1
  change |pairing (signed b D) (φ x - φ y)| = cutNorm b (φ x - φ y) at d
  rw [← d,← potential_difference]
  exact (cut_bound_iff _ x y (Real.sqrt_nonneg 3) (Real.sq_sqrt (by norm_num))).mp
    (h.cut_bound D x y)

theorem plane_iff_hull (hn : 2 ≤ n) (hp : Function.Injective p) (hb : IsBottleneck p b) :
    (∃ φ, IsExtension p b φ) ↔ ∃ φ, OnHull p b φ := by
  constructor
  · rintro ⟨φ,h⟩
    exact ⟨φ,restrict_extension h hn⟩
  rintro ⟨φ,h⟩
  exact ⟨_,(h.via_projection hn hp hb).1⟩

/-- The conclusion is the original theorem's exact specification on
the entire plane. There is no supplied triangulation or retraction. -/
theorem noncollinear_plane (hp : Function.Injective p) (sp : Spans p) :
    ∃ b, IsBottleneck p b ∧ ∃ φ, IsExtension p b φ :=
  noncollinear_of_retraction hp sp (hull_retraction p (by have := span_size sp; omega))

theorem noncollinear_with_table (hp : Function.Injective p) (sp : Spans p)
    (hb : IsBottleneck p b) : ∃ φ, IsExtension p b φ := by
  obtain ⟨c,hc,sol⟩ := noncollinear_plane hp sp
  rw [hb.unique hc]
  exact sol

/-- Exact remaining goal for Task E7. -/
def CollinearHull : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ p : Sites n, Function.Injective p → ¬ Spans p →
    ∀ b, IsBottleneck p b → ∃ φ, OnHull p b φ

theorem theorem11_iff_collinear_hull : Theorem11 ↔ CollinearHull := by
  rw [theorem11_iff]
  constructor
  · intro all n hn p hp _ b hb
    exact (plane_iff_hull hn hp hb).mp (all n hn p hp b hb)
  intro linear n hn p hp b hb
  by_cases sp : Spans p
  · exact noncollinear_with_table hp sp hb
  exact (plane_iff_hull hn hp hb).mpr (linear n hn p hp sp b hb)

end UltrametricPotentials.Hull
