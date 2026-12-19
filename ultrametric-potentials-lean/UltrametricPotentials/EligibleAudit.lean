import EligibleChecks
open UltrametricPotentials

-- Statements in Draft 8, Section 6.4
#print Eligible
#print EligibleGraph.AtLevel
#print EligibleGraph.PlaneGraph
#check EligibleGraph.task_E1
#check EligibleGraph.unique_plane_graph
#check IsBottleneck.eligible_bottleneck
#check EligibleGraph.light_iff
#check EligibleGraph.empty_diameter
#check EligibleGraph.EmptyDiameter.closed_iff
#check EligibleGraph.eligible_disjoint
#check EligibleGraph.eligible_intersection
#check EligibleGraph.disk_segment

-- Consequences for weak Delaunay cells
#print EligibleGraph.DelaunayEdge
#check EligibleGraph.EmptyDiameter.intersection
#print EligibleGraph.OnEmptyCircle
#check EligibleGraph.forced_endpoints
#check EligibleGraph.forced_pair

-- Ties, shared endpoints, cocircularity and collinearity
#check EligibleExamples.sides
#check EligibleExamples.diagonals
#check EligibleExamples.adjacent
#check EligibleExamples.opposite
#check EligibleExamples.weak_crossing
#check EligibleExamples.gaps

-- EligibleConnectivity.lean
#print axioms Eligible.reverse
#print axioms EligibleGraph.Light
#print axioms EligibleGraph.exit_step
#print axioms EligibleGraph.exists_light
#print axioms EligibleGraph.Light.eligible
#print axioms EligibleGraph.light_iff
#print axioms EligibleGraph.AtLevel
#print axioms IsBottleneck.eligible_cut
#print axioms IsBottleneck.reach_iff_eligible
#print axioms IsBottleneck.eligible_bottleneck
#print axioms IsBottleneck.eligible_connected

-- EligibleDiameter.lean
#print axioms EligibleGraph.power
#print axioms EligibleGraph.power_left
#print axioms EligibleGraph.power_right
#print axioms EligibleGraph.power_dist
#print axioms EligibleGraph.power_center
#print axioms EligibleGraph.distSq_pos
#print axioms EligibleGraph.shorter
#print axioms EligibleGraph.EmptyDiameter
#print axioms EligibleGraph.empty_diameter
#print axioms EligibleGraph.EmptyDiameter.outside
#print axioms EligibleGraph.EmptyDiameter.nonneg
#print axioms EligibleGraph.EmptyDiameter.closed_iff
#print axioms EligibleGraph.mem_segment_iff
#print axioms EligibleGraph.mem_open_iff
#print axioms EligibleGraph.power_on_edge
#print axioms EligibleGraph.power_nonpos
#print axioms EligibleGraph.EmptyDiameter.site_iff
#print axioms EligibleGraph.EmptyDiameter.no_site

-- EligibleSeparation.lean
#print axioms EligibleGraph.DelaunayEdge
#print axioms EligibleGraph.EmptyDiameter.delaunay
#print axioms EligibleGraph.separator
#print axioms EligibleGraph.separator_affine
#print axioms EligibleGraph.separator_diameters
#print axioms EligibleGraph.separator_nonpos
#print axioms EligibleGraph.EmptyDiameter.one_strict
#print axioms EligibleGraph.EmptyDiameter.separator_pos
#print axioms EligibleGraph.EmptyDiameter.avoids
#print axioms EligibleGraph.EmptyDiameter.intersection

-- EligibleCells.lean
#print axioms EligibleGraph.OnEmptyCircle
#print axioms EligibleGraph.separator_convex
#print axioms EligibleGraph.EmptyDiameter.left_in_cell
#print axioms EligibleGraph.forced_endpoints
#print axioms EligibleGraph.forced_pair

-- EligibleEmbedding.lean
#print axioms EligibleGraph.disk_segment
#print axioms EligibleGraph.nearest
#print axioms EligibleGraph.eligible_avoids
#print axioms EligibleGraph.eligible_intersection
#print axioms EligibleGraph.eligible_disjoint
#print axioms EligibleGraph.PlaneGraph
#print axioms EligibleGraph.task_E1
#print axioms EligibleGraph.unique_plane_graph

-- EligibleChecks.lean
#print axioms EligibleExamples.square
#print axioms EligibleExamples.square_inj
#print axioms EligibleExamples.three
#print axioms EligibleExamples.sides
#print axioms EligibleExamples.diagonals
#print axioms EligibleExamples.adjacent
#print axioms EligibleExamples.opposite
#print axioms EligibleExamples.weak_crossing
#print axioms EligibleExamples.line
#print axioms EligibleExamples.line_inj
#print axioms EligibleExamples.gaps
