import SquarePerturbation
open UltrametricPotentials UltrametricPotentials.Moments

-- The path, metric model and all constraint definitions
#print Perturb.rebuild
#print Perturb.tip
#print Perturb.ear
#print Perturb.move
#print Perturb.PositivePolygon
#print Perturb.Motion
#print Perturb.InFace
#print Perturb.position
#print Perturb.Walk
#print Perturb.fanDist
#print Perturb.Within
#print Perturb.Slack
#print Perturb.FeasibleFan
#print Perturb.FanChange
#print Perturb.SameTable

-- The geometric construction
#check Perturb.rebuild_spec
#check Perturb.rebuild_original
#check Perturb.motion_interval
#check Perturb.PositivePolygon.triangulation
#check Perturb.PositivePolygon.fan_distance
#check Perturb.fan_path
#check Perturb.section_5_4

-- The input disk, energy comparison and tie-break
#print Perturb.objective
#print Perturb.Selected
#print Perturb.Active
#check Perturb.retriangulation
#check Perturb.disk_perturbation
#check Perturb.no_slack_minimum
#check Perturb.no_slack_disk
#check Perturb.active_diagonal
#check Perturb.Example.exact_competitor

-- CircleRebuild.lean
#print axioms Moments.Perturb.disc_original
#print axioms Moments.Perturb.positive_base
#print axioms Moments.Perturb.signed_sq
#print axioms Moments.Perturb.signed_original
#print axioms Moments.Perturb.frame_left
#print axioms Moments.Perturb.frame_difference
#print axioms Moments.Perturb.rebuild_spec
#print axioms Moments.Perturb.rebuild_original

-- CircleContinuity.lean
#print axioms Moments.Perturb.cont_sq
#print axioms Moments.Perturb.cont_area
#print axioms Moments.Perturb.cont_proj
#print axioms Moments.Perturb.cont_disc
#print axioms Moments.Perturb.cont_signed
#print axioms Moments.Perturb.cont_rebuild
#print axioms Moments.Perturb.stays_pos
#print axioms Moments.Perturb.stays_valid
#print axioms Moments.Perturb.eventually_bounded
#print axioms Moments.Perturb.small_interval

-- TwoTriangles.lean
#print axioms Moments.Perturb.two_faces
#print axioms Moments.Perturb.fixed
#print axioms Moments.Perturb.Lengths.spokes
#print axioms Moments.Perturb.Lengths.sides
#print axioms Moments.Perturb.TwoFaces.tip_zero
#print axioms Moments.Perturb.TwoFaces.ear_zero
#print axioms Moments.Perturb.TwoFaces.start
#print axioms Moments.Perturb.TwoFaces.tip_cont
#print axioms Moments.Perturb.TwoFaces.tip_valid
#print axioms Moments.Perturb.TwoFaces.ear_valid
#print axioms Moments.Perturb.TwoFaces.cont_at
#print axioms Moments.Perturb.TwoFaces.cont_zero
#print axioms Moments.Perturb.TwoFaces.local_motion

-- FanVariation.lean
#print axioms Moments.Perturb.PositivePolygon.support
#print axioms Moments.Perturb.PositivePolygon.strict
#print axioms Moments.Perturb.length_sq
#print axioms Moments.Perturb.length_symmetric
#print axioms Moments.Perturb.fixed_bounds
#print axioms Moments.Perturb.preserves_support
#print axioms Moments.Perturb.preserves_slack
#print axioms Moments.Perturb.motion_interval
#print axioms Moments.Perturb.Motion.shorter

-- FanWalk.lean
#print axioms Moments.Perturb.triangle_length
#print axioms Moments.Perturb.segment_length
#print axioms Moments.Perturb.Walk.lower
#print axioms Moments.Perturb.Walk.append
#print axioms Moments.Perturb.face_step
#print axioms Moments.Perturb.Walk.reverse
#print axioms Moments.Perturb.position_corner
#print axioms Moments.Perturb.position_radial
#print axioms Moments.Perturb.radial_one
#print axioms Moments.Perturb.radial_face
#print axioms Moments.Perturb.corner_face
#print axioms Moments.Perturb.realized

-- FanOrder.lean
#print axioms Moments.Perturb.PositivePolygon.faces
#print axioms Moments.Perturb.PositivePolygon.at_root
#print axioms Moments.Perturb.PositivePolygon.triple
#print axioms Moments.Perturb.PositivePolygon.spoke_meet
#print axioms Moments.Perturb.crossing_order

-- FanIsometry.lean
#print axioms Moments.Perturb.corner_end
#print axioms Moments.Perturb.corner_start
#print axioms Moments.Perturb.PositivePolygon.crossing
#print axioms Moments.Perturb.PositivePolygon.walk_to
#print axioms Moments.Perturb.PositivePolygon.ordered_walk
#print axioms Moments.Perturb.PositivePolygon.walk
#print axioms Moments.Perturb.PositivePolygon.fan_distance
#print axioms Moments.Perturb.PositivePolygon.fan_squared

-- FanCompetitor.lean
#print axioms Moments.Perturb.SameTable.transfer
#print axioms Moments.Perturb.SameTable.slack
#print axioms Moments.Perturb.PositivePolygon.geometric
#print axioms Moments.Perturb.PositivePolygon.is_fan
#print axioms Moments.Perturb.Motion.polygon
#print axioms Moments.Perturb.Motion.fan_change
#print axioms Moments.Perturb.FanChange.decreases
#print axioms Moments.Perturb.FanChange.fixed_sides
#print axioms Moments.Perturb.fan_path
#print axioms Moments.Perturb.section_5_4

-- MinimumContradiction.lean
#print axioms Moments.Perturb.Within.slack_of_inactive
#print axioms Moments.Perturb.SameTable.energy
#print axioms Moments.Perturb.PositivePolygon.energy
#print axioms Moments.Perturb.no_slack_minimum
#print axioms Moments.Perturb.positive_of_disk
#print axioms Moments.Perturb.metric_of_disk
#print axioms Moments.Perturb.retriangulation
#print axioms Moments.Perturb.disk_perturbation
#print axioms Moments.Perturb.no_slack_disk
#print axioms Moments.Perturb.active_diagonal

-- SquarePerturbation.lean
#print axioms Moments.Perturb.Example.root_ratio
#print axioms Moments.Perturb.Example.tip_value
#print axioms Moments.Perturb.Example.ear_value
#print axioms Moments.Perturb.Example.moved
#print axioms Moments.Perturb.Example.same_lengths
#print axioms Moments.Perturb.Example.convex
#print axioms Moments.Perturb.Example.distances
#print axioms Moments.Perturb.Example.exact_competitor
