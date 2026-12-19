import ProjectionChecks
open UltrametricPotentials

-- Task E6 and its geometric input
#print distSq
#print Hull.Nearest
#print Hull.Projects
#print Hull.Retraction
#print Hull.projectHull
#check Hull.nearest_unique
#check Hull.Nearest.normal
#check Hull.Nearest.pythagorean
#check Hull.Nearest.firm
#check Hull.Projects.nonexpanding
#check Hull.project_eq_iff
#check Hull.project_distance
#check Hull.project_segment
#check Hull.project_continuous
#check Hull.task_E6

-- The full-plane conclusion and the outstanding case
#print IsExtension
#print Theorem11
#check Hull.OnHull.via_projection
#check Hull.plane_iff_hull
#check Hull.noncollinear_plane
#check Hull.noncollinear_with_table
#print Hull.CollinearHull
#check Hull.theorem11_iff_collinear_hull

-- Concrete checks
#check Hull.constant_projection
#check Hull.square_edge_projection
#check Hull.square_vertex_projection
#check Hull.sloped_projection
#check Hull.product_counterexample
#check Hull.square_plane

-- ProjectionMinimum.lean
#print axioms Hull.Nearest
#print axioms Hull.euclidean_le_iff
#print axioms Hull.Nearest.minimizes
#print axioms Hull.nearest_exists
#print axioms Hull.distance_along
#print axioms Hull.Nearest.normal
#print axioms Hull.inner_identity
#print axioms Hull.Nearest.pythagorean
#print axioms Hull.nearest_iff_normal
#print axioms Hull.Nearest.unique
#print axioms Hull.nearest_unique

-- ProjectionFirm.lean
#print axioms Hull.Nearest.firm
#print axioms Hull.Nearest.short
#print axioms Hull.Nearest.fixes
#print axioms Hull.Projects
#print axioms Hull.Projects.unique
#print axioms Hull.Projects.fixed
#print axioms Hull.Projects.idempotent
#print axioms Hull.Projects.range
#print axioms Hull.Projects.nonexpanding
#print axioms Hull.product_comparison
#print axioms Hull.Projects.continuous

-- HullProjection.lean
#print axioms Hull.region_compact
#print axioms Hull.region_convex
#print axioms Hull.region_nonempty
#print axioms Hull.projectHull
#print axioms Hull.projects_hull
#print axioms Hull.Projects.retraction
#print axioms Hull.hull_retraction
#print axioms Hull.project_distance
#print axioms Hull.project_firm
#print axioms Hull.project_continuous
#print axioms Hull.project_segment
#print axioms Hull.project_eq_iff
#print axioms Hull.task_E6

-- ProjectionExtension.lean
#print axioms Hull.OnHull.via_projection
#print axioms Hull.restrict_extension
#print axioms Hull.plane_iff_hull
#print axioms Hull.noncollinear_plane
#print axioms Hull.noncollinear_with_table
#print axioms Hull.CollinearHull
#print axioms Hull.theorem11_iff_collinear_hull

-- ProjectionChecks.lean
#print axioms Hull.constant_projection
#print axioms Hull.square_edge_projection
#print axioms Hull.square_vertex_projection
#print axioms Hull.sloped
#print axioms Hull.sloped_projection
#print axioms Hull.product_counterexample
#print axioms Hull.square_plane
