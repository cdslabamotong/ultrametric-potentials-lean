import DualChecks
open UltrametricPotentials

-- Statement in Draft 8, Section 6.4
#print Dual.Face
#print Dual.OnLeft
#print Dual.Crossing
#print Dual.graph
#print Dual.retained
#print SimpleGraph.IsAcyclic
#check Dual.retained_iff
#check Dual.shared_side
#check Dual.interior_adjacency
#check Dual.task_E3
#check Dual.component_tree
#check Dual.unique_path
#check Dual.plane_forest

-- Geometry, exactness and the bridge criterion
#check Dual.star_radius
#check Dual.lower_link
#print Dual.ClosedOn
#check Dual.potential
#check Dual.zero_on_edges
#print Dual.Current
#check Dual.Current.unique
#check Dual.avoiding_current
#check Dual.bridge
#check Dual.forest

-- Nonvacuity and a negative control
#check Dual.square_bridge
#check Dual.hub_test

-- DualStar.lean
#print axioms Dual.continuous_flat
#print axioms Dual.closed_cell
#print axioms Dual.star_radius
#print axioms Dual.convex_box
#print axioms Dual.along_continuous
#print axioms Dual.segment_connected
#print axioms Dual.lower_vertex
#print axioms Dual.lower_convex
#print axioms Dual.near_lower

-- DualLink.lean
#print axioms Dual.patch
#print axioms Dual.mem_patch
#print axioms Dual.closed_patch
#print axioms Dual.edge_patch
#print axioms Dual.lower_link

-- DualPotential.lean
#print axioms Dual.Skew
#print axioms Dual.curl
#print axioms Dual.ClosedOn
#print axioms Dual.height_exists
#print axioms Dual.edge_of_members
#print axioms Dual.local_difference
#print axioms Dual.Initial
#print axioms Dual.Integrates
#print axioms Dual.extend_value
#print axioms Dual.integrate_initial
#print axioms Dual.potential
#print axioms Dual.zero_on_edges

-- DualSides.lean
#print axioms Dual.Face
#print axioms Dual.OnLeft
#print axioms Dual.Turn
#print axioms Dual.OnLeft.ends
#print axioms Dual.OnLeft.edge
#print axioms Dual.OnLeft.opposite
#print axioms Dual.OnLeft.unique
#print axioms Dual.turn_or
#print axioms Dual.Turn.left
#print axioms Dual.side_or
#print axioms Dual.turn_iff
#print axioms Dual.Crossing
#print axioms Dual.Crossing.reverse
#print axioms Dual.Crossing.ne
#print axioms Dual.crossing_of_shared

-- DualCurrent.lean
#print axioms Dual.mark
#print axioms Dual.step
#print axioms Dual.delta
#print axioms Dual.step_skew
#print axioms Dual.step_one
#print axioms Dual.step_away
#print axioms Dual.step_zero
#print axioms Dual.curl_mark
#print axioms Dual.curl_step
#print axioms Dual.Current
#print axioms Dual.unit_current
#print axioms Dual.trivial_current
#print axioms Dual.Current.join
#print axioms Dual.Current.unique

-- DualBridges.lean
#print axioms Dual.graph
#print axioms Dual.adj_iff
#print axioms Dual.other_step
#print axioms Dual.avoiding_current
#print axioms Dual.bridge
#print axioms Dual.forest

-- DualForest.lean
#print axioms Dual.retained
#print axioms Dual.common_pair
#print axioms Dual.retained_iff
#print axioms Dual.shared_side
#print axioms Dual.interior_adjacency
#print axioms Dual.task_E3
#print axioms Dual.component_tree
#print axioms Dual.unique_path
#print axioms Dual.plane_forest

-- DualChecks.lean
#print axioms Dual.square_bridge
#print axioms Dual.hub
#print axioms Dual.hub_inj
#print axioms Dual.hub_spans
#print axioms Dual.spokes
#print axioms Dual.hub_faces
#print axioms Dual.triangle_cycle
#print axioms Dual.hub_test
