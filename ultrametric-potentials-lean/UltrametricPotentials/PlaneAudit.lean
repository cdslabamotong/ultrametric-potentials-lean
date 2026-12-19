import PlaneChecks
open UltrametricPotentials

-- Formal specification and results
#print Delaunay.Spans
#print Delaunay.cell
#print Delaunay.Subface
#print Delaunay.Edge
#print Delaunay.LeftFace
#print Delaunay.BoundaryGap
#print Delaunay.Triangulates
#print Delaunay.EmptyCircles
#print Delaunay.Retains
#check Delaunay.task_E2
#check Delaunay.plane_data
#check Delaunay.Triangulates.edge_meet
#check Delaunay.Triangulates.interior

-- Main construction
#check Delaunay.generic_refinement
#check Delaunay.lower_cover
#check Delaunay.Exposed.meet
#check Delaunay.Lower.circle
#check Delaunay.site_in_cell
#check Delaunay.side_incidence
#check Delaunay.BoundaryGap.endpoints
#check Delaunay.family_triangulates

-- Concrete regression checks
#check Delaunay.square_test
#check Delaunay.base_test

-- LiftPlane.lean
#print axioms Delaunay.Spans
#print axioms Delaunay.Flat
#print axioms Delaunay.Below
#print axioms Delaunay.sheet
#print axioms Delaunay.flat_const
#print axioms Delaunay.flat_area
#print axioms Delaunay.Flat.tilt
#print axioms Delaunay.Flat.along
#print axioms Delaunay.flat_sheet
#print axioms Delaunay.sheet_on
#print axioms Delaunay.Flat.interpolate_three
#print axioms Delaunay.Spans.off

-- LiftTies.lean
#print axioms Delaunay.Test
#print axioms Delaunay.gap
#print axioms Delaunay.external
#print axioms Delaunay.Refines
#print axioms Delaunay.Generic
#print axioms Delaunay.bump
#print axioms Delaunay.bump_zero
#print axioms Delaunay.gap_bump
#print axioms Delaunay.gap_continuous
#print axioms Delaunay.small_bump
#print axioms Delaunay.refine_finite
#print axioms Delaunay.generic_refinement
#print axioms Delaunay.Refines.original
#print axioms Delaunay.Generic.strict

-- LiftPivot.lean
#print axioms Delaunay.Lower
#print axioms Delaunay.pivot
#print axioms Delaunay.Spans.through
#print axioms Delaunay.Lower.of_contacts
#print axioms Delaunay.second_pivot
#print axioms Delaunay.lower_exists
#print axioms Delaunay.best_exists

-- LiftHull.lean
#print axioms Delaunay.cell
#print axioms Delaunay.cell_mono
#print axioms Delaunay.cell_subset
#print axioms Delaunay.in_cell
#print axioms Delaunay.cell_pair
#print axioms Delaunay.Flat.compare
#print axioms Delaunay.Flat.positive_site
#print axioms Delaunay.tri_subset
#print axioms Delaunay.cell_triangle

-- LiftCover.lean
#print axioms Delaunay.best_side
#print axioms Delaunay.lower_cover

-- LiftFaces.lean
#print axioms Delaunay.Exposed
#print axioms Delaunay.Lower.exposed
#print axioms Delaunay.Exposed.lower
#print axioms Delaunay.small_tilt
#print axioms Delaunay.Lower.subface
#print axioms Delaunay.Exposed.meet

-- LiftCircle.lean
#print axioms Delaunay.paraboloid
#print axioms Delaunay.Lower.circle
#print axioms Delaunay.site_in_cell

-- LiftIncidence.lean
#print axioms Delaunay.family
#print axioms Delaunay.mem_family
#print axioms Delaunay.Subface
#print axioms Delaunay.Edge
#print axioms Delaunay.LeftFace
#print axioms Delaunay.Edge.reverse
#print axioms Delaunay.subface_exposed
#print axioms Delaunay.left_iff
#print axioms Delaunay.Lower.unique_left
#print axioms Delaunay.side_incidence
#print axioms Delaunay.family_cover
#print axioms Delaunay.family_circle

-- LiftBoundary.lean
#print axioms Delaunay.BoundaryGap
#print axioms Delaunay.line_power
#print axioms Delaunay.line_endpoint
#print axioms Delaunay.BoundaryGap.endpoints

-- PlaneTriangulation.lean
#print axioms Delaunay.Triangulates
#print axioms Delaunay.EmptyCircles
#print axioms Delaunay.Retains
#print axioms Delaunay.EmptyCircles.subface
#print axioms Delaunay.family_triangulates
#print axioms Delaunay.Triangulates.retains
#print axioms Delaunay.Triangulates.edge_site
#print axioms Delaunay.Triangulates.edge_meet
#print axioms Delaunay.Triangulates.interior
#print axioms Delaunay.task_E2
#print axioms Delaunay.plane_data

-- PlaneChecks.lean
#print axioms Delaunay.square_spans
#print axioms Delaunay.square_diagonal
#print axioms Delaunay.square_test
#print axioms Delaunay.splitBase
#print axioms Delaunay.base_inj
#print axioms Delaunay.base_spans
#print axioms Delaunay.base_gaps
#print axioms Delaunay.base_test
