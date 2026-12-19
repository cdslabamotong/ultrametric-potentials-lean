import ProjectionExtension
import PlaneChecks

/-! Boundary, degeneracy, metric and extension checks for Task E6. -/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Hull
open Intrinsic
open scoped Classical

variable {S : Set Plane} {x y z a c : Plane} {R : Plane → Plane}
  {n : ℕ} {p : Sites n} {b : Table n} {φ : Coordinates n}

open Delaunay EligibleExamples Moments.Flip

theorem constant_projection (n : ℕ) (hn : 0 < n) (x a : Plane) :
    projectHull (fun _ : Fin n => a) hn x = a := by
  apply (project_eq_iff _ _ _ _).mpr
  exact ⟨site_mem (fun _ : Fin n => a) ⟨0,hn⟩,by intro i; simp [dot,rel]⟩

theorem square_edge_projection :
    projectHull square (by decide) (1/2,-2) = (1/2,0) := by
  apply (project_eq_iff _ _ _ _).mpr
  constructor
  · have h := Hull.edge_mem square 0 1 (r:=1/2) (by norm_num)
    norm_num [interpolate,square] at h
    exact h
  intro i
  fin_cases i <;> norm_num [dot,rel,square,three]

theorem square_vertex_projection :
    projectHull square (by decide) (2,3) = (1,1) := by
  apply (project_eq_iff _ _ _ _).mpr
  constructor
  · exact site_mem square 2
  intro i
  fin_cases i <;> norm_num [dot,rel,square,three]

def sloped : Sites 2 := fun i => if i.val = 0 then (0,0) else (2,1)

theorem sloped_projection :
    projectHull sloped (by decide) (1,1) = (6/5,3/5) := by
  apply (project_eq_iff _ _ _ _).mpr
  constructor
  · have h := Hull.edge_mem sloped 0 1 (r:=3/5) (by norm_num)
    norm_num [interpolate,sloped] at h
    exact h
  intro i
  fin_cases i <;> norm_num [dot,rel,sloped]

/-- The same Euclidean projection can increase the ambient product
distance. This example checks the distinction in the specification. -/
theorem product_counterexample :
    let R := projectHull sloped (by decide)
    distSq (R (1,1)) (R (0,0)) < distSq (1,1) (0,0) ∧
    dist (R (1,1)) (R (0,0)) > dist ((1,1) : Plane) (0,0) := by
  have z : projectHull sloped (by decide) (0,0) = (0,0) :=
    (hull_retraction sloped (by decide)).fixes _ (site_mem sloped 0)
  dsimp only
  rw [sloped_projection,z]
  norm_num [distSq,Prod.dist_eq,Real.dist_eq,max_def]

/-- A single full-plane extension of the square realizes the trace
of the projected midpoint at an exterior point. -/
theorem square_plane :
    ∃ (b : Table 4) (φ : Coordinates 4), IsBottleneck square b ∧
      IsExtension square b φ ∧ φ (1/2,-2) = lineWeights 0 1 (1/2) := by
  obtain ⟨b,hb,φ,g,_,_⟩ := noncollinear_hull square_inj square_spans
  refine ⟨b,φ ∘ projectHull square (by decide),hb,
    (g.via_projection (by decide) square_inj hb).1,?_⟩
  rw [Function.comp_apply,square_edge_projection]
  have h := g.trace 0 1 (sides hb).1 (1/2) (by norm_num)
  norm_num [interpolate,square] at h
  exact h

end UltrametricPotentials.Hull
