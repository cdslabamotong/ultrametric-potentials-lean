import ReductionChecks
open UltrametricPotentials UltrametricPotentials.Moments

-- Main implication on the walk quotient
#print Present.Oriented
#print Present.StrictFaces
#print Collapse.cornerDist
#print Reduce.Interpolation
#print Reduce.MetricCases
#print Reduce.Solution
#check Reduce.section_5_1_disk
#check Reduce.metric_to_chart

-- Local geometry, exact cost, and outside traces
#print Reduce.seg
#print Reduce.tri
#check Reduce.crossing
#check Reduce.overlap
#check Reduce.patch_union
#check Reduce.flip_walk
#check Reduce.flip_metric
#check Reduce.delete_zero_metric
#print Reduce.Arm
#print Reduce.Disk
#print Reduce.Fits
#print Reduce.Accept
#print Reduce.Solves
#check Reduce.flip_iff
#check Reduce.flip_valid
#check Reduce.positive_drop
#check Reduce.flat_drop
#check Reduce.flip_drop

-- Finite descent
#print Reduce.charge
#print Reduce.mass
#print Reduce.Route
#print Reduce.Stop
#check Reduce.no_infinite_flips
#check Reduce.finite_reduction
#check Reduce.Route.preserve
#check Reduce.Route.rim
#check Reduce.numbered_positive

-- Reduction to smaller disks
#print Reduce.Data
#print Reduce.TightRule
#print Reduce.Smaller
#check Reduce.zero_split
#check Reduce.zero_join
#check Reduce.merge_iff
#check Reduce.reduce_zero
#check Reduce.boundary_slack
#check Reduce.reduce_boundary
#check Reduce.section_5_1_reduction
#check Reduce.segment_base

-- Transfer to and from the normalized presentation model
#print Reduce.Code
#print Reduce.ChartMap
#check Reduce.outer_iff
#check Reduce.Local.descend
#check Reduce.route_bound
#check Reduce.route_sharp
#check Reduce.pattern_reduction
#check Reduce.degenerate_reduction

-- Regression examples
#check Reduce.Check.collapsed_diagonal
#check Reduce.Check.positive_neighbor
#check Reduce.Check.nonmaximal_edge
#check Reduce.Check.pentagon

-- ReductionPlane.lean
#print axioms Moments.Reduce.start
#print axioms Moments.Reduce.finish
#print axioms Moments.Reduce.rev
#print axioms Moments.Reduce.seg_swap
#print axioms Moments.Reduce.seg_self
#print axioms Moments.Reduce.seg_sub
#print axioms Moments.Reduce.seg_split
#print axioms Moments.Reduce.rotate_tri
#print axioms Moments.Reduce.swap_tri
#print axioms Moments.Reduce.edge₁
#print axioms Moments.Reduce.edge₂
#print axioms Moments.Reduce.edge₃
#print axioms Moments.Reduce.flat_tri
#print axioms Moments.Reduce.sub_tri
#print axioms Moments.Reduce.cover_tri

-- PatchGluing.lean
#print axioms Moments.Reduce.balance
#print axioms Moments.Reduce.crossing
#print axioms Moments.Reduce.len_split
#print axioms Moments.Reduce.len_zero
#print axioms Moments.Reduce.Short.sub
#print axioms Moments.Reduce.Short.change
#print axioms Moments.Reduce.Short.paste
#print axioms Moments.Reduce.paste_tri
#print axioms Moments.Reduce.paste_seg

-- DiskArms.lean
#print axioms Moments.Reduce.Fits.change
#print axioms Moments.Reduce.Fits.short
#print axioms Moments.Reduce.solve_swap
#print axioms Moments.Reduce.focus_iff
#print axioms Moments.Reduce.solve_turn
#print axioms Moments.Reduce.rot_charge
#print axioms Moments.Reduce.focus_mass
#print axioms Moments.Reduce.focus_valid

-- DiagonalReplacement.lean
#print axioms Moments.Reduce.tri_rev
#print axioms Moments.Reduce.old_patch
#print axioms Moments.Reduce.new_patch
#print axioms Moments.Reduce.flip_iff
#print axioms Moments.Reduce.flip_areas
#print axioms Moments.Reduce.flip_valid
#print axioms Moments.Reduce.flip_size

-- FlatDiameter.lean
#print axioms Moments.Reduce.len_pos
#print axioms Moments.Reduce.line_param
#print axioms Moments.Reduce.diameter
#print axioms Moments.Reduce.internal
#print axioms Moments.Reduce.shorter
#print axioms Moments.Reduce.on_line
#print axioms Moments.Reduce.flat_drop
#print axioms Moments.Reduce.positive_drop
#print axioms Moments.Reduce.flip_drop

-- ReductionChain.lean
#print axioms Moments.Reduce.Route.preserve
#print axioms Moments.Reduce.Route.valid
#print axioms Moments.Reduce.Route.size
#print axioms Moments.Reduce.Route.mass_le
#print axioms Moments.Reduce.arms_finite
#print axioms Moments.Reduce.disks_finite
#print axioms Moments.Reduce.routes_finite
#print axioms Moments.Reduce.minimum_route
#print axioms Moments.Reduce.no_infinite_flips

-- ReductionStop.lean
#print axioms Moments.Reduce.Rooted.turn
#print axioms Moments.Reduce.every_arm
#print axioms Moments.Reduce.every_root
#print axioms Moments.Reduce.Flat.turn
#print axioms Moments.Reduce.longest
#print axioms Moments.Reduce.terminal
#print axioms Moments.Reduce.finite_reduction

-- BoundaryRules.lean
#print axioms Moments.Reduce.ends_anchor
#print axioms Moments.Reduce.tight_anchor
#print axioms Moments.Reduce.Fits.ends
#print axioms Moments.Reduce.change_first
#print axioms Moments.Reduce.add_side
#print axioms Moments.Reduce.close_arm
#print axioms Moments.Reduce.side_bound
#print axioms Moments.Reduce.Data.same
#print axioms Moments.Reduce.Data.rule

-- ZeroEdges.lean
#print axioms Moments.Reduce.collapse_identify
#print axioms Moments.Reduce.zero_join
#print axioms Moments.Reduce.zero_split
#print axioms Moments.Reduce.zero_base
#print axioms Moments.Reduce.merge_forward
#print axioms Moments.Reduce.merge_reverse
#print axioms Moments.Reduce.merge_iff
#print axioms Moments.Reduce.all_first
#print axioms Moments.Reduce.reduce_zero

-- CollapsedFaces.lean
#print axioms Moments.Reduce.boundary_slack
#print axioms Moments.Reduce.boundary_join
#print axioms Moments.Reduce.reduce_boundary
#print axioms Moments.Reduce.reduction_step
#print axioms Moments.Reduce.section_5_1_reduction

-- ArmEncoding.lean
#print axioms Moments.Reduce.encode
#print axioms Moments.Reduce.Code.split
#print axioms Moments.Reduce.Code.size
#print axioms Moments.Reduce.Code.oriented
#print axioms Moments.Reduce.supported
#print axioms Moments.Reduce.enlarge
#print axioms Moments.Reduce.edge_point
#print axioms Moments.Reduce.edge_param
#print axioms Moments.Reduce.on_edge
#print axioms Moments.Reduce.edge_image
#print axioms Moments.Reduce.triangle_image

-- ArmPasting.lean
#print axioms Moments.Reduce.block_sub
#print axioms Moments.Reduce.merge_canvas
#print axioms Moments.Reduce.Canvas.move
#print axioms Moments.Reduce.writes_change
#print axioms Moments.Reduce.build_canvas

-- ArmRestriction.lean
#print axioms Moments.Reduce.factor_chart
#print axioms Moments.Reduce.written_eq
#print axioms Moments.Reduce.restrict_canvas
#print axioms Moments.Reduce.outer_iff

-- QuotientMaps.lean
#print axioms Moments.Reduce.Local.walk
#print axioms Moments.Reduce.Local.global_bound
#print axioms Moments.Reduce.Local.descend
#print axioms Moments.Reduce.projected
#print axioms Moments.Reduce.project_local
#print axioms Moments.Reduce.projected_corner
#print axioms Moments.Reduce.end_trace
#print axioms Moments.Reduce.ChartMap.mark
#print axioms Moments.Reduce.trace_ends
#print axioms Moments.Reduce.endpoint_iff

-- PatternReduction.lean
#print axioms Moments.Reduce.at_index
#print axioms Moments.Reduce.at_symbol
#print axioms Moments.Reduce.at_corner
#print axioms Moments.Reduce.trunc_position
#print axioms Moments.Reduce.reference_map
#print axioms Moments.Reduce.initial_valid
#print axioms Moments.Reduce.ref_dist
#print axioms Moments.Reduce.data_of_bounds
#print axioms Moments.Reduce.route_bound
#print axioms Moments.Reduce.route_sharp
#print axioms Moments.Reduce.follows_trace
#print axioms Moments.Reduce.pattern_reduction

-- PatchMetric.lean
#print axioms Moments.Reduce.overlap
#print axioms Moments.Reduce.patch_union
#print axioms Moments.Reduce.old_overlap
#print axioms Moments.Reduce.replace_walk
#print axioms Moments.Reduce.redundant_walk
#print axioms Moments.Reduce.patch_step
#print axioms Moments.Reduce.halves_walk
#print axioms Moments.Reduce.flip_walk
#print axioms Moments.Reduce.flip_metric
#print axioms Moments.Reduce.delete_zero_metric

-- BoundaryOrderReduction.lean
#print axioms Moments.Reduce.inside_length
#print axioms Moments.Reduce.rim_length
#print axioms Moments.Reduce.Route.rim
#print axioms Moments.Reduce.sequence_cut
#print axioms Moments.Reduce.inside_code
#print axioms Moments.Reduce.code_inside
#print axioms Moments.Reduce.read_word
#print axioms Moments.Reduce.arm_numbering

-- RenumberDisk.lean
#print axioms Moments.Reduce.sorted_eq
#print axioms Moments.Reduce.Code.strict
#print axioms Moments.Reduce.outer_cut
#print axioms Moments.Reduce.numbered_positive
#print axioms Moments.Reduce.witness_bounds
#print axioms Moments.Reduce.numbered_metric

-- ReductionBase.lean
#print axioms Moments.Reduce.parameter
#print axioms Moments.Reduce.interpolate_side
#print axioms Moments.Reduce.segment_base
#print axioms Moments.Reduce.empty_disk

-- DegenerateReduction.lean
#print axioms Moments.Reduce.Interpolation.constant
#print axioms Moments.Reduce.trace_value
#print axioms Moments.Reduce.positive_input
#print axioms Moments.Reduce.degenerate_reduction

-- DiskReduction.lean
#print axioms Moments.Reduce.rim_distance
#print axioms Moments.Reduce.metric_to_chart
#print axioms Moments.Reduce.section_5_1_disk

-- ReductionChecks.lean
#print axioms Moments.Reduce.Check.mid
#print axioms Moments.Reduce.Check.axis_length
#print axioms Moments.Reduce.Check.collapsed_diagonal
#print axioms Moments.Reduce.Check.nonmaximal_edge
#print axioms Moments.Reduce.Check.positive_neighbor
#print axioms Moments.Reduce.Check.pentagon
