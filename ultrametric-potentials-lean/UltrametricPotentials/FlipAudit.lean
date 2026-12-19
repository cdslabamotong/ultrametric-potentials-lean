import FlipExamples
import FlipDescent
open UltrametricPotentials UltrametricPotentials.Moments

-- Exact definitions for Draft 5, Task A
#print Flip.PairPos
#print Flip.ConvexQuad
#print Flip.height
#print Flip.weight
#print Flip.pairCost
#print Flip.phi
#print Flip.defect
#print Flip.interp
#print Flip.slope
#print Flip.Downward
#check Flip.task_A
#check Flip.task_A_realized
#check Flip.task_A_disk

-- Algebraic and geometric criteria
#check Flip.signed_identity
#check Flip.cost_identity
#check Flip.defect_extrapolate
#check Flip.convex_of_defect
#check Flip.exact_drop
#check Flip.interp_mix
#check Flip.jump
#check Flip.bend_iff
#check Flip.first_peak
#check Flip.ConvexQuad.test
#check Flip.ConvexQuad.convex
#check Flip.ConvexQuad.cross

-- Material walks and disk invariant
#print Flip.slice
#print Flip.splitCells
#print Flip.newCells
#check Flip.convex_flip_walk
#check Flip.replace_pair
#check Flip.realized_metric
#check Flip.phi_difference
#check Flip.flip_traces

-- Conditional termination and exact examples
#print Flip.Steps
#check Flip.Steps.preserve
#check Flip.reachable_minimum
#check Flip.no_infinite_descent
#check Flip.minimum_no_bend
#check Flip.Check.convex
#check Flip.Check.crossed
#check Flip.Check.costs
#check Flip.Check.bend
#check Flip.Check.decreasing
#check Flip.Check.unchanged
#check Flip.Check.increasing
#check Flip.Check.increasing_samples

-- FlipWeights.lean
#print axioms Moments.Flip.rotate_weight
#print axioms Moments.Flip.total_area
#print axioms Moments.Flip.signed_identity
#print axioms Moments.Flip.cost_identity
#print axioms Moments.Flip.both_positive
#print axioms Moments.Flip.convex_of_defect
#print axioms Moments.Flip.drop_of_defect

-- FlipBend.lean
#print axioms Moments.Flip.interp_along
#print axioms Moments.Flip.interp_nodes
#print axioms Moments.Flip.defect_extrapolate
#print axioms Moments.Flip.interp_defect_zero
#print axioms Moments.Flip.jump
#print axioms Moments.Flip.seam_equal
#print axioms Moments.Flip.after_iff
#print axioms Moments.Flip.slope_affine
#print axioms Moments.Flip.bend_iff
#print axioms Moments.Flip.bend_flip

-- FlipGeometry.lean
#print axioms Moments.Flip.ConvexQuad.other
#print axioms Moments.Flip.ConvexQuad.meet
#print axioms Moments.Flip.in_halfplane
#print axioms Moments.Flip.tri_test
#print axioms Moments.Flip.PairPos.shared
#print axioms Moments.Flip.ConvexQuad.test
#print axioms Moments.Flip.ConvexQuad.same_patch
#print axioms Moments.Flip.ConvexQuad.convex
#print axioms Moments.Flip.ConvexQuad.cross

-- FlipWalk.lean
#print axioms Moments.Flip.patch_step
#print axioms Moments.Flip.patch_walk
#print axioms Moments.Flip.convex_flip_walk
#print axioms Moments.Flip.convex_flip_metric
#print axioms Moments.Flip.patch_injective
#print axioms Moments.Flip.recover_slice
#print axioms Moments.Flip.replace_pair

-- FlipRealized.lean
#print axioms Moments.Flip.tile_image
#print axioms Moments.Flip.tile_injective
#print axioms Moments.Flip.side_image
#print axioms Moments.Flip.restore_pair
#print axioms Moments.Flip.realized_metric

-- FlipDisk.lean
#print axioms Moments.Flip.phi_turn
#print axioms Moments.Flip.phi_swap
#print axioms Moments.Flip.phi_patch
#print axioms Moments.Flip.phi_difference
#print axioms Moments.Flip.positive_focus
#print axioms Moments.Flip.pair_positive
#print axioms Moments.Flip.flip_positive
#print axioms Moments.Flip.flip_rim
#print axioms Moments.Flip.solve_patch
#print axioms Moments.Flip.flip_traces

-- FlipCriterion.lean
#print axioms Moments.Flip.Downward.strict
#print axioms Moments.Flip.first_peak
#print axioms Moments.Flip.interp_mix
#print axioms Moments.Flip.exact_drop
#print axioms Moments.Flip.task_A
#print axioms Moments.Flip.task_A_realized
#print axioms Moments.Flip.task_A_disk

-- FlipExamples.lean
#print axioms Moments.Flip.Check.convex
#print axioms Moments.Flip.Check.crossed
#print axioms Moments.Flip.Check.costs
#print axioms Moments.Flip.Check.bend
#print axioms Moments.Flip.Check.decreasing
#print axioms Moments.Flip.Check.unchanged
#print axioms Moments.Flip.Check.increasing
#print axioms Moments.Flip.Check.increasing_samples

-- FlipDescent.lean
#print axioms Moments.Flip.Steps.size
#print axioms Moments.Flip.Steps.positive
#print axioms Moments.Flip.Steps.rim
#print axioms Moments.Flip.Steps.preserve
#print axioms Moments.Flip.Steps.monotone
#print axioms Moments.Flip.reachable_minimum
#print axioms Moments.Flip.no_infinite_descent
#print axioms Moments.Flip.minimum_no_bend
