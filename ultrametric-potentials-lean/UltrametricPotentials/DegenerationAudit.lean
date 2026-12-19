import SharpCollapse
open UltrametricPotentials UltrametricPotentials.Moments

-- Abstract points, cell membership and intrinsic distance
#print Perturb.length
#print Perturb.position
#print Vary.Path
#print Vary.travel
#print Collapse.Steps
#print Collapse.Joined
#print Collapse.Moves
#print Collapse.Probability
#print Collapse.maxMove
#print Collapse.intrinsic
#print Collapse.simplex
#print Collapse.domain
#print Collapse.cells
#print Collapse.Boundary
#print Collapse.diskDist

-- Walk compression and the Euclidean coefficient
#check Collapse.compress
#check Collapse.travel_stability
#check Collapse.point_displacement
#check Collapse.intrinsic_max
#check Collapse.section_5_1_bound
#check Collapse.section_5_1_eps

-- Metric quotients and limits
#print Collapse.Boundary.zero
#print Collapse.Boundary.Space
#print Collapse.Boundary.project
#check Collapse.Boundary.projection_eq
#check Collapse.Boundary.face_distance
#check Collapse.Boundary.quotient_bound
#check Collapse.uniform_on_disk
#check Collapse.disk_uniformContinuous
#check Collapse.disk_uniform_limit
#check Collapse.quotient_uniform_limit

-- Compatibility with prior code
#print Collapse.cornerDist
#check Collapse.bounds_closed
#check Collapse.objective_continuous
#check Collapse.tiebreak_continuous
#check Collapse.placement_bound
#check Collapse.original_bound
#check Collapse.fan_distance_eq
#check Collapse.fan_bound

-- Two collapsed faces attaining equality
#print Collapse.Example.origin
#print Collapse.Example.flat
#check Collapse.Example.zero_fan
#check Collapse.Example.distance_four
#check Collapse.Example.equality_case

-- ShortWalk.lean
#print axioms Moments.Collapse.Steps.path
#print axioms Moments.Collapse.Budget.weaken
#print axioms Moments.Collapse.Budget.step
#print axioms Moments.Collapse.shortcuts
#print axioms Moments.Collapse.compress
#print axioms Moments.Collapse.Joined.refl
#print axioms Moments.Collapse.Joined.cell
#print axioms Moments.Collapse.Joined.trans
#print axioms Moments.Collapse.reverse_path
#print axioms Moments.Collapse.Joined.symm
#print axioms Moments.Collapse.joined_of_path

-- WalkStability.lean
#print axioms Moments.Collapse.Moves.symm
#print axioms Moments.Collapse.Moves.step
#print axioms Moments.Collapse.Steps.transport
#print axioms Moments.Collapse.travel_one_way
#print axioms Moments.Collapse.travel_stability
#print axioms Moments.Collapse.travel_nonneg
#print axioms Moments.Collapse.travel_self
#print axioms Moments.Collapse.travel_symm
#print axioms Moments.Collapse.travel_triangle

-- VertexDisplacement.lean
#print axioms Moments.Collapse.square_mean
#print axioms Moments.Collapse.displacement_sq
#print axioms Moments.Collapse.point_displacement
#print axioms Moments.Collapse.indices_nonempty
#print axioms Moments.Collapse.le_maxMove
#print axioms Moments.Collapse.maxMove_nonneg
#print axioms Moments.Collapse.maxMove_le
#print axioms Moments.Collapse.intrinsic_bound
#print axioms Moments.Collapse.intrinsic_max

-- AbstractFaces.lean
#print axioms Moments.Collapse.corner_mem
#print axioms Moments.Collapse.simplex_injective
#print axioms Moments.Collapse.count_cells
#print axioms Moments.Collapse.Boundary.weights
#print axioms Moments.Collapse.Boundary.corner_in
#print axioms Moments.Collapse.Boundary.to_vertex
#print axioms Moments.Collapse.Boundary.to_point
#print axioms Moments.Collapse.Boundary.join
#print axioms Moments.Collapse.same_face
#print axioms Moments.Collapse.section_5_1_bound
#print axioms Moments.Collapse.section_5_1_eps

-- CollapsedMetric.lean
#print axioms Moments.Collapse.Boundary.nonneg
#print axioms Moments.Collapse.Boundary.self
#print axioms Moments.Collapse.Boundary.symm
#print axioms Moments.Collapse.Boundary.triangle
#print axioms Moments.Collapse.Boundary.invariant
#print axioms Moments.Collapse.Boundary.projection_dist
#print axioms Moments.Collapse.Boundary.projection_eq
#print axioms Moments.Collapse.Boundary.projection_onto
#print axioms Moments.Collapse.Boundary.face_distance
#print axioms Moments.Collapse.Boundary.quotient_bound

-- UniformDegeneration.lean
#print axioms Moments.Collapse.delta_exists
#print axioms Moments.Collapse.length_of_close
#print axioms Moments.Collapse.nearby_vertices
#print axioms Moments.Collapse.uniform_on_disk
#print axioms Moments.Collapse.disk_uniformContinuous
#print axioms Moments.Collapse.vertices_close
#print axioms Moments.Collapse.disk_uniform_limit
#print axioms Moments.Collapse.quotient_uniform_limit

-- PlacementStability.lean
#print axioms Moments.Collapse.corner_eq
#print axioms Moments.Collapse.corner_bound
#print axioms Moments.Collapse.corner_continuous
#print axioms Moments.Collapse.objective_continuous
#print axioms Moments.Collapse.tiebreak_continuous
#print axioms Moments.Collapse.bounds_closed
#print axioms Moments.Collapse.placement_bound
#print axioms Moments.Collapse.original_bound

-- FanCollapse.lean
#print axioms Moments.Collapse.fan_count
#print axioms Moments.Collapse.fan_boundary
#print axioms Moments.Collapse.fan_cell
#print axioms Moments.Collapse.fan_steps
#print axioms Moments.Collapse.fan_distance_eq
#print axioms Moments.Collapse.fan_bound
#print axioms Moments.Collapse.fan_continuous

-- SharpCollapse.lean
#print axioms Moments.Collapse.Example.displacement
#print axioms Moments.Collapse.Example.zero_fan
#print axioms Moments.Collapse.Example.first_coordinate
#print axioms Moments.Collapse.Example.second_coordinate
#print axioms Moments.Collapse.Example.step_bound
#print axioms Moments.Collapse.Example.test_lower
#print axioms Moments.Collapse.Example.distance_four
#print axioms Moments.Collapse.Example.equality_case
