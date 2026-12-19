import HullContinuity

/-!
# Draft 8, Section 6.4, Task E5

The maps of any given family glue. Then choose such a family and
specialize to the triangulation supplied by E2. The intrinsic map on a
disk is recovered everywhere by composition with development. -/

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

/-- No coordination of the disk choices is required. Uniqueness on
the hull is relative to those choices. -/
theorem Family.glue (a : Family p b F) (hb : IsBottleneck p b)
    (u : Triangulates p F) (keep : Retains F p b) :
    ∃ φ, Glues a φ ∧ OnHull p b φ ∧
      ∀ ψ, Glues a ψ → Set.EqOn φ ψ (region p) := by
  have g := a.glues hb u
  exact ⟨a.paste,g,g.onHull hb u keep,fun _ h => g.unique h u⟩

/-- Points in possibly different intrinsic disks that develop to the
same point have the same probability coordinates. -/
theorem Family.compatible (a : Family p b F) (hb : IsBottleneck p b) (u : Triangulates p F)
    (D E : (retained p b F).ConnectedComponent)
    (v : (a D).sheet.model.Space) (w : (a E).sheet.model.Space)
    (eq : (a D).sheet.model.dev v = (a E).sheet.model.dev w) :
    (a D).map v = (a E).map w := by
  have g := a.glues hb u
  rw [← g.disk D v,← g.disk E w,eq]

theorem span_size (sp : Spans p) : 2 ≤ n := by
  obtain ⟨i,j,k,d⟩ := sp
  have ne : i ≠ j := by
    rintro rfl
    exact d (Moments.repeatPair _ _)
  have z : 1 < (univ : Finset (Fin n)).card :=
    one_lt_card.mpr ⟨_,mem_univ _,_,mem_univ _,ne⟩
  rwa [card_fin] at z

/-- Existence of the disks and a simultaneous map on the hull of
any triangulation retaining all eligible edges. -/
theorem task_E5 (hp : Function.Injective p) (hb : IsBottleneck p b)
    (u : Triangulates p F) (keep : Retains F p b) :
    ∃ (a : Family p b F) (φ : Coordinates n), Glues a φ ∧ OnHull p b φ ∧
      ∀ ψ, Glues a ψ → Set.EqOn φ ψ (region p) := by
  obtain ⟨a⟩ := family_exists hp hb u keep
  exact ⟨a,a.glue hb u keep⟩

/-- E1 through E5, starting from the sites. The existential map is
outside the quantifiers over cuts, edges, parameters and hull points. -/
theorem noncollinear_hull (hp : Function.Injective p) (sp : Spans p) :
    ∃ b, IsBottleneck p b ∧ ∃ φ, OnHull p b φ ∧ ContinuousOn φ (region p) ∧
      ∀ (D : Cut n) (x : Plane), x ∈ region p → ∀ y ∈ region p,
        3 * (UltrametricPotentials.potential b φ D x - UltrametricPotentials.potential b φ D y)^2 ≤
          4 * distSq x y := by
  obtain ⟨b,F,hb,_,u,_,keep⟩ := plane_data hp sp
  obtain ⟨_,φ,_,h,_⟩ := task_E5 hp hb u keep
  have hn := span_size sp
  exact ⟨b,hb,φ,h,h.continuous hn (hb.toUltra hp),fun D _ hx _ hy => h.cut_bound hn D hx hy⟩

end UltrametricPotentials.Hull
