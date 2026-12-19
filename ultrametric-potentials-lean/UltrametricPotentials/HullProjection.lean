import ProjectionFirm
import HullTransfer

/-!
# Draft 8, Section 6.4, Task E6

Orthogonal projection onto the convex hull of any nonempty finite list
of sites, allowing collinear and repeated sites. -/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Hull
open Intrinsic
open scoped Classical

variable {S : Set Plane} {x y z a c : Plane} {R : Plane → Plane}
  {n : ℕ} {p : Sites n} {b : Table n} {φ : Coordinates n}

open Delaunay

theorem region_compact (p : Sites n) : IsCompact (region p) :=
  (Set.finite_range p).isCompact_convexHull

theorem region_convex (p : Sites n) : Convex ℝ (region p) :=
  convex_convexHull ℝ (Set.range p)

theorem region_nonempty (p : Sites n) (hn : 0 < n) : (region p).Nonempty :=
  ⟨_,site_mem p ⟨0,hn⟩⟩

/-- Choose the minimizer of the explicit squared Euclidean distance. -/
def projectHull (p : Sites n) (hn : 0 < n) (x : Plane) : Plane :=
  (nearest_exists (region_compact p) (region_nonempty p hn) x).choose

theorem projects_hull (p : Sites n) (hn : 0 < n) :
    Projects (region p) (projectHull p hn) :=
  fun x => (nearest_exists (region_compact p) (region_nonempty p hn) x).choose_spec

theorem Projects.retraction (h : Projects (region p) R) : Retraction p R :=
  ⟨fun x => (h x).mem,fun x => (h x).fixes,fun x y => (h x).short (h y) (region_convex p)⟩

theorem hull_retraction (p : Sites n) (hn : 0 < n) : Retraction p (projectHull p hn) :=
  (projects_hull p hn).retraction

theorem project_distance (p : Sites n) (hn : 0 < n) (x y : Plane) :
    euclidean (projectHull p hn x) (projectHull p hn y) ≤ euclidean x y :=
  (projects_hull p hn).nonexpanding (region_convex p) x y

theorem project_firm (p : Sites n) (hn : 0 < n) (x y : Plane) :
    distSq (projectHull p hn x) (projectHull p hn y) +
      distSq (x - projectHull p hn x) (y - projectHull p hn y) ≤ distSq x y :=
  (projects_hull p hn x).firm (projects_hull p hn y) (region_convex p)

theorem project_continuous (p : Sites n) (hn : 0 < n) :
    Continuous (projectHull p hn) :=
  (projects_hull p hn).continuous (region_convex p)

theorem project_segment (p : Sites n) (hn : 0 < n) (i j : Fin n)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    projectHull p hn (interpolate (p i) (p j) t) = interpolate (p i) (p j) t :=
  (hull_retraction p hn).fixes _ (edge_mem p i j ht)

/-- Checking the normal inequality just at the original sites suffices. -/
theorem project_eq_iff (p : Sites n) (hn : 0 < n) (x a : Plane) :
    projectHull p hn x = a ↔ a ∈ region p ∧ ∀ i, dot (rel a x) (rel a (p i)) ≤ 0 := by
  constructor
  · rintro rfl
    have h := projects_hull p hn x
    exact ⟨h.mem,fun i => h.normal (region_convex p) (site_mem p i)⟩
  rintro ⟨m,test⟩
  apply (projects_hull p hn x).unique (region_convex p)
  refine (nearest_iff_normal (region_convex p)).mpr ⟨m,?_⟩
  have flat : Flat (fun z => dot (rel a x) (rel a z)) := by
    refine ⟨x.1 - a.1,x.2 - a.2,-dot (rel a x) a,fun z => ?_⟩
    simp only [dot,rel]
    ring
  intro z hz
  exact (flat.compare (flat_const 0) (convex_univ : Convex ℝ (Set.univ : Set Plane))
    (by rintro _ ⟨i,rfl⟩; exact ⟨test i,fun _ => Set.mem_univ _⟩) hz).1

/-- Uniqueness is asserted for nearest-point projections. Every such
projection supplies the nonexpanding retraction required by E5. -/
theorem task_E6 (p : Sites n) (hn : 0 < n) :
    ∃! R : Plane → Plane, Projects (region p) R ∧ Retraction p R := by
  have h := projects_hull p hn
  exact ⟨projectHull p hn,⟨h,h.retraction⟩,fun _ g => g.1.unique (region_convex p) h⟩

end UltrametricPotentials.Hull
