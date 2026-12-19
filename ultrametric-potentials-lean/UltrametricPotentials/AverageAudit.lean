import AverageChecks
open UltrametricPotentials UltrametricPotentials.Moments

-- Inputs checked in Tasks A4 and B
#print Flip.SmallerCoordinates
#print Flip.goodSquares
#check Flip.task_A4
#check Flip.good_support_nonneg

-- Compactness and the separating vector
#print Flip.Averaging.upper
#check Flip.Averaging.nearest_upper
#check Flip.Averaging.nearest_halfspace
#check Flip.Averaging.positive_representation
#check Flip.Averaging.hull_compact
#check Flip.Averaging.strict_separator
#check Flip.Averaging.support_implies_membership
#check Flip.Averaging.simultaneous

-- The good disks and diagonal projection
#check Flip.good_upper_closed
#print Flip.good_hull_membership
#print Flip.diagonals
#check Flip.diagonal_card
#check Flip.diagonal_average
#check Flip.average_all_pairs
#print Flip.task_C

-- The full family and its chosen maps on the quotient factors
#print Flip.DiskAverage
#check Flip.task_C_with_maps
#check Flip.DiskAverage.exact_side
#check Flip.DiskAverage.side_sum
#check Flip.DiskAverage.trace
#print Flip.DiskAverage.weightedDist
#check Flip.DiskAverage.corners_short
#check Flip.DiskAverage.corners_tight

-- Examples
#check Flip.AverageCheck.no_single
#check Flip.AverageCheck.half_each
#check Flip.AverageCheck.two_simultaneous
#check Flip.AverageCheck.triangle
#check Flip.AverageCheck.quadrilateral
#check Flip.AverageCheck.repeated_labels

-- NearestUpper.lean
#print axioms Moments.Flip.Averaging.upper
#print axioms Moments.Flip.Averaging.mem_upper
#print axioms Moments.Flip.Averaging.upper_closed
#print axioms Moments.Flip.Averaging.gapSq
#print axioms Moments.Flip.Averaging.raised
#print axioms Moments.Flip.Averaging.gap_continuous
#print axioms Moments.Flip.Averaging.raise_best
#print axioms Moments.Flip.Averaging.nearest_upper
#print axioms Moments.Flip.Averaging.gap_positive
#print axioms Moments.Flip.Averaging.gap_dot
#print axioms Moments.Flip.Averaging.segment_expansion
#print axioms Moments.Flip.Averaging.nearest_halfspace

-- HullCompact.lean
#print axioms Moments.Flip.Averaging.positive_representation
#print axioms Moments.Flip.Averaging.combinations
#print axioms Moments.Flip.Averaging.combinations_compact
#print axioms Moments.Flip.Averaging.hull_eq
#print axioms Moments.Flip.Averaging.hull_compact

-- OrthantSeparation.lean
#print axioms Moments.Flip.Averaging.upper_convex
#print axioms Moments.Flip.Averaging.strict_separator
#print axioms Moments.Flip.Averaging.support_implies_membership
#print axioms Moments.Flip.Averaging.simultaneous

-- DiagonalCount.lean
#print axioms Moments.Flip.diagonals
#print axioms Moments.Flip.mem_diagonals
#print axioms Moments.Flip.triangle_diagonals
#print axioms Moments.Flip.diagonals_succ
#print axioms Moments.Flip.diagonal_card_succ
#print axioms Moments.Flip.twice_diagonal_card
#print axioms Moments.Flip.diagonal_card

-- GoodHull.lean
#print axioms Moments.Flip.good_upper_closed
#print axioms Moments.Flip.good_hull_membership
#print axioms Moments.Flip.diagonalPair
#print axioms Moments.Flip.restrictDiagonals
#print axioms Moments.Flip.diagonal_average

-- DiskAverages.lean
#print axioms Moments.Flip.table_nonneg
#print axioms Moments.Flip.table_symm
#print axioms Moments.Flip.table_zero
#print axioms Moments.Flip.average_side
#print axioms Moments.Flip.average_all_pairs
#print axioms Moments.Flip.task_C

-- AverageMaps.lean
#print axioms Moments.Flip.DiskAverage
#print axioms Moments.Flip.task_C_with_maps
#print axioms Moments.Flip.DiskAverage.good
#print axioms Moments.Flip.DiskAverage.exact_side
#print axioms Moments.Flip.DiskAverage.side_sum
#print axioms Moments.Flip.DiskAverage.trace
#print axioms Moments.Flip.DiskAverage.Tuple
#print axioms Moments.Flip.DiskAverage.tupleCorner
#print axioms Moments.Flip.DiskAverage.weightedDist
#print axioms Moments.Flip.DiskAverage.corner_formula
#print axioms Moments.Flip.DiskAverage.corners_short
#print axioms Moments.Flip.DiskAverage.corners_tight

-- AverageChecks.lean
#print axioms Moments.Flip.AverageCheck.left
#print axioms Moments.Flip.AverageCheck.right
#print axioms Moments.Flip.AverageCheck.two
#print axioms Moments.Flip.AverageCheck.target
#print axioms Moments.Flip.AverageCheck.two_compact
#print axioms Moments.Flip.AverageCheck.no_single
#print axioms Moments.Flip.AverageCheck.two_support
#print axioms Moments.Flip.AverageCheck.half_each
#print axioms Moments.Flip.AverageCheck.two_simultaneous
#print axioms Moments.Flip.AverageCheck.triangle
#print axioms Moments.Flip.AverageCheck.quadrilateral
#print axioms Moments.Flip.AverageCheck.repeated_labels
