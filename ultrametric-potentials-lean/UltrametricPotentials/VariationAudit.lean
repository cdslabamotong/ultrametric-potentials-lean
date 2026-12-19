import MinimumEquilibrium
open UltrametricPotentials UltrametricPotentials.Moments

-- Geometry, indexing and the two comparisons
#print Indexed
#print Vary.Triangle
#print Vary.Triangular
#print Vary.Placement
#print Vary.Path
#print Vary.travel
#print Vary.Preserves
#print Vary.distances
#print Vary.LocalMinimum
#print Perturb.Selected
#print Perturb.Within
#print Perturb.Slack
#print PositiveWeights
#print Perturb.objective
#check Vary.placement_unique
#check Vary.original_travel
#check Vary.travel_lower

-- First-order expansions, route counting and rates
#print Vary.Rate
#print Vary.Jet
#print Vary.change
#print Vary.Matches
#print Vary.Tracks
#print Vary.work
#print RoutePiece
#print coefficient
#print tau
#print routedStress
#check Vary.Regular.onto
#check Vary.Regular.realize
#check Vary.slope_split
#check Vary.route_major
#check Vary.energy_major
#check Vary.minimum_test
#check Vary.multipliers

-- Conclusions for one and the same stress
#print Stationary
#print Vary.Sign
#print Equilibrium
#print VisibleStress
#check Vary.stationary_at_minimum
#check Vary.equilibrium_at_minimum
#check Vary.angles_and_sides
#check Vary.selected_active
#print Vary.UltraBounds
#check Vary.selected_visible

-- VariationRate.lean
#print axioms Moments.Vary.rc
#print axioms Moments.Vary.line
#print axioms Moments.Vary.Rate.at_zero
#print axioms Moments.Vary.Rate.cont
#print axioms Moments.Vary.Rate.smooth
#print axioms Moments.Vary.Rate.congr
#print axioms Moments.Vary.Rate.add
#print axioms Moments.Vary.Rate.sub
#print axioms Moments.Vary.Rate.mul
#print axioms Moments.Vary.Rate.scale
#print axioms Moments.Vary.Rate.square
#print axioms Moments.Vary.Rate.div
#print axioms Moments.Vary.Rate.sqrt
#print axioms Moments.Vary.Rate.min_right
#print axioms Moments.Vary.Rate.minimum
#print axioms Moments.Vary.Rate.unique
#print axioms Moments.Vary.Rate.sum

-- VertexVelocity.lean
#print axioms Moments.Vary.Vel.start
#print axioms Moments.Vary.Vel.cont
#print axioms Moments.Vary.Vel.unique
#print axioms Moments.Vary.Vel.const
#print axioms Moments.Vary.Vel.sq
#print axioms Moments.Vary.Jet.start
#print axioms Moments.Vary.Jet.cont
#print axioms Moments.Vary.Jet.edge
#print axioms Moments.Vary.ds_swap
#print axioms Moments.Vary.Vel.distance
#print axioms Moments.Vary.Smooth.const
#print axioms Moments.Vary.Smooth.add
#print axioms Moments.Vary.Smooth.sub
#print axioms Moments.Vary.Smooth.mul
#print axioms Moments.Vary.Smooth.div
#print axioms Moments.Vary.Smooth.square
#print axioms Moments.Vary.Smooth.sqrt
#print axioms Moments.Vary.Smooth.signed
#print axioms Moments.Vary.triangle_velocity

-- SideMotion.lean
#print axioms Moments.Vary.linear_vel
#print axioms Moments.Vary.stretch
#print axioms Moments.Vary.extend_length
#print axioms Moments.Vary.extend_velocity
#print axioms Moments.Vary.two_rows
#print axioms Moments.Vary.close_corner

-- OpenCycle.lean
#print axioms Moments.Vary.Goal.left
#print axioms Moments.Vary.Goal.right
#print axioms Moments.Vary.fwd
#print axioms Moments.Vary.closing
#print axioms Moments.Vary.back
#print axioms Moments.Vary.arm_goal
#print axioms Moments.Vary.arm_edge

-- CycleLift.lean
#print axioms Moments.Vary.Regular.lift
#print axioms Moments.Vary.Regular.onto
#print axioms Moments.Vary.Regular.realize
#print axioms Moments.Vary.ear_exists
#print axioms Moments.Vary.side_edge
#print axioms Moments.Vary.regular_disk

-- SideMultipliers.lean
#print axioms Moments.Vary.work_linear
#print axioms Moments.Vary.match_edges
#print axioms Moments.Vary.work_split
#print axioms Moments.Vary.kill_basis
#print axioms Moments.Vary.multipliers
#print axioms Moments.Vary.work_eq_variation

-- CellWalk.lean
#print axioms Moments.Vary.assembly
#print axioms Moments.Vary.Path.lower
#print axioms Moments.Vary.Path.append
#print axioms Moments.Vary.oneStep
#print axioms Moments.Vary.Path.bound
#print axioms Moments.Vary.sameCell
#print axioms Moments.Vary.reachable
#print axioms Moments.Vary.travel_pos
#print axioms Moments.Vary.Path.loss
#print axioms Moments.Vary.travel_lower

-- BarycentricMotion.lean
#print axioms Moments.Vary.Coordinates.vertex
#print axioms Moments.Vary.Coordinates.jet
#print axioms Moments.Vary.Coordinates.mean_bound
#print axioms Moments.Vary.Coordinates.close
#print axioms Moments.Vary.Coordinates.lower
#print axioms Moments.Vary.Coordinates.preserve

-- StraightVariation.lean
#print axioms Moments.Vary.Major.join
#print axioms Moments.Vary.Major.zero
#print axioms Moments.Vary.slope_split
#print axioms Moments.Vary.straight_cut
#print axioms Moments.Vary.straight_major

-- RoutePartition.lean
#print axioms Moments.Vary.on_geodesic
#print axioms Moments.Vary.line_metric
#print axioms Moments.Vary.Chain.parts
#print axioms Moments.Vary.Chain.partition
#print axioms Moments.Vary.Chain.extend_left
#print axioms Moments.Vary.Chain.extend_right
#print axioms Moments.Vary.routed_iff
#print axioms Moments.Vary.routed_points
#print axioms Moments.Vary.routed_disjoint
#print axioms Moments.Vary.cut_smaller
#print axioms Moments.Vary.interior_symm

-- RouteMajorant.lean
#print axioms Moments.Vary.route_cut
#print axioms Moments.Vary.route_single
#print axioms Moments.Vary.route_swap
#print axioms Moments.Vary.route_clear
#print axioms Moments.Vary.route_major

-- EnergyMajorant.lean
#print axioms Moments.Vary.original_travel
#print axioms Moments.Vary.Coordinates.original
#print axioms Moments.Vary.collect
#print axioms Moments.Vary.energy_major

-- RootedTests.lean
#print axioms Moments.Vary.Jet.orientation
#print axioms Moments.Vary.anchor_fixed
#print axioms Moments.Vary.Jet.anchor
#print axioms Moments.Vary.tracks_anchor
#print axioms Moments.Vary.work_relative
#print axioms Moments.Vary.old_side
#print axioms Moments.Vary.new_side
#print axioms Moments.Vary.feasible

-- ConstrainedVariation.lean
#print axioms Moments.Vary.minimum_test
#print axioms Moments.Vary.tests_of_minimum
#print axioms Moments.Vary.first_variation
#print axioms Moments.Vary.slack_side
#print axioms Moments.Vary.equilibrium
#print axioms Moments.Vary.active_of_minimum

-- TightBoundary.lean
#print axioms Moments.Vary.side_projection
#print axioms Moments.Vary.boundary_nonpos
#print axioms Moments.Vary.tight_sides

-- TriangleCharts.lean
#print axioms Moments.Vary.chart_eval
#print axioms Moments.Vary.chart_affine
#print axioms Moments.Vary.node_sum
#print axioms Moments.Vary.node_pos
#print axioms Moments.Vary.node_place
#print axioms Moments.Vary.Triangle.vertex
#print axioms Moments.Vary.Triangle.evaluate

-- CompatibleCharts.lean
#print axioms Moments.Vary.charts_equal
#print axioms Moments.Vary.place_sum
#print axioms Moments.Vary.coordinates_exist

-- MeshPlacement.lean
#print axioms Moments.Vary.nested_mix
#print axioms Moments.Vary.Placement.realize
#print axioms Moments.Vary.Placement.evaluate
#print axioms Moments.Vary.placement_unique

-- MinimumEquilibrium.lean
#print axioms Moments.Vary.local_comparison
#print axioms Moments.Vary.stationary_at_minimum
#print axioms Moments.Vary.equilibrium_at_minimum
#print axioms Moments.Vary.angles_and_sides
#print axioms Moments.Vary.selected_active
#print axioms Moments.Vary.tight_clear
#print axioms Moments.Vary.selected_visible
