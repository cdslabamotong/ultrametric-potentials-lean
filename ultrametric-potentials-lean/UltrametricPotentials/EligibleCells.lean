import EligibleSeparation
import Mathlib.Analysis.Convex.Hull

/-!
# Which cells can meet an eligible segment?

A weak empty circle may pass through any number of sites. If the convex
hull of some sites on that circle meets the open eligible edge, both
endpoints belong to the chosen set. This needs no maximality assumption.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials
open Relation Finset
open scoped Classical

variable {n : ℕ} {p : Sites n} {b : Table n} {i j k l : Fin n}

namespace EligibleGraph
variable {A B C D X : Plane} {t : ℝ}


/-- All sites lie on or outside the circle. The sites indexed by S
are on the circle. The parameter r is the squared radius. -/
def OnEmptyCircle (p : Sites n) (S : Set (Fin n)) : Prop :=
  ∃ (O : Plane) (r : ℝ), (∀ a, r ≤ distSq O (p a)) ∧ ∀ a ∈ S, distSq O (p a) = r

/-- Nonnegative values, with at most one permitted zero, are preserved
under convex combinations for this affine function. -/
theorem separator_convex (A B O : Plane) (r : ℝ) (Y : Plane) :
    Convex ℝ {X | 0 ≤ separator A B O r X ∧ (separator A B O r X = 0 → X = Y)} := by
  apply convex_iff_openSegment_subset.mpr
  rintro u ⟨hu,eu⟩ v ⟨hv,ev⟩ x m
  obtain ⟨t,ht,rfl⟩ := mem_open_iff.mp m
  have a := sub_pos.mpr ht.2
  have l := mul_nonneg a.le hu
  have d := mul_nonneg ht.1.le hv
  simp only [Set.mem_setOf_eq,separator_affine]
  refine ⟨add_nonneg l d, fun h => ?_⟩
  have u0 := eu (hu.eq_or_lt.resolve_right fun pos =>
    ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos a pos) d) h).symm
  have v0 := ev (hv.eq_or_lt.resolve_right fun pos =>
    ne_of_gt (add_pos_of_nonneg_of_pos l (mul_pos ht.1 pos)) h).symm
  rw [u0,v0]
  ext <;> simp only [interpolate] <;> ring

variable {S : Set (Fin n)}

theorem EmptyDiameter.left_in_cell (h : EmptyDiameter p i j)
    (hp : Function.Injective p) (ij : i ≠ j) (circle : OnEmptyCircle p S)
    (m : X ∈ openSegment ℝ (p i) (p j)) (inCell : X ∈ convexHull ℝ (p '' S)) :
    i ∈ S := by
  obtain ⟨O,r,out,on⟩ := circle
  by_contra hi
  let F := separator (p i) (p j) O r
  have sub : p '' S ⊆ {x | 0 ≤ F x ∧ (F x = 0 → x = p j)} := by
    rintro _ ⟨k,hk,rfl⟩
    simp only [Set.mem_setOf_eq,F,separator,on k hk,sub_self,sub_zero]
    refine ⟨h.nonneg k,fun hk0 => ?_⟩
    by_cases e : k = j
    · exact congrArg p e
    exact (ne_of_gt (h k (fun w => hi (w ▸ hk)) e) hk0).elim
  obtain ⟨v,w⟩ := convexHull_min sub (separator_convex _ _ _ _ _) inCell
  have f : F X ≤ 0 := separator_nonpos (out i) (out j) (openSegment_subset_segment _ _ _ m)
  exact h.no_site hp ij j (w (le_antisymm f v) ▸ m)

theorem forced_endpoints (hp : Function.Injective p) (hb : IsBottleneck p b)
    (e : Eligible p b i j) (circle : OnEmptyCircle p S)
    (m : X ∈ openSegment ℝ (p i) (p j)) (inCell : X ∈ convexHull ℝ (p '' S)) :
    i ∈ S ∧ j ∈ S := by
  constructor
  · exact (empty_diameter hp hb e).left_in_cell hp e.1 circle m inCell
  rw [openSegment_symm] at m
  exact (empty_diameter hp hb (e.reverse hb)).left_in_cell hp e.1.symm circle m inCell

/-- For a cover by empty-circle triangles this says every eligible pair
is a side of at least one triangle. The cover is an explicit input. -/
theorem forced_pair (hp : Function.Injective p) (hb : IsBottleneck p b)
    (e : Eligible p b i j) {cells : Set (Set (Fin n))}
    (empty : ∀ S ∈ cells, OnEmptyCircle p S)
    (cover : ∀ X ∈ convexHull ℝ (Set.range p), ∃ S ∈ cells, X ∈ convexHull ℝ (p '' S)) :
    ∃ S ∈ cells, i ∈ S ∧ j ∈ S := by
  have m : interpolate (p i) (p j) (1/2) ∈ openSegment ℝ (p i) (p j) :=
    mem_open_iff.mpr ⟨_,by norm_num [Set.mem_Ioo],rfl⟩
  have site (a : Fin n) := subset_convexHull ℝ (Set.range p) (Set.mem_range_self a)
  have a := (convex_convexHull ℝ (Set.range p)).segment_subset (site i) (site j)
  obtain ⟨S,hS,v⟩ := cover _ (a (openSegment_subset_segment _ _ _ m))
  exact ⟨S,hS,forced_endpoints hp hb e (empty S hS) m v⟩

end EligibleGraph
end UltrametricPotentials
