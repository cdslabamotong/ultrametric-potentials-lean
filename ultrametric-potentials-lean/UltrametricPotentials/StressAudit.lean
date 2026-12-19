import RoutedVariation
import RhombusCheck
open UltrametricPotentials

-- Inputs, conventions and conclusions of Lemma 5.2
#print Moments.StrictPolygon
#print Moments.Equilibrium
#print Moments.NonnegDiagonals
#print Moments.pairs
#print Moments.stressForm
#print Moments.AffineOnVertices
#check Moments.lemma_5_2
#check Moments.stress_zero_iff_affine
#check Moments.stress_negative

-- Construction and exact defect identity
#print Moments.SupportingFan
#print Moments.fanScale
#print Moments.fanSlope
#print Moments.StressFrame
#print Moments.pathEnergy
#print Moments.defect
#print Moments.loss
#check Moments.SupportingFan.frame
#check Moments.StressFrame.normalization
#check Moments.StressFrame.cut_sum
#check Moments.IncreasingFromOne.cauchy
#check Moments.defect_next
#check Moments.StressFrame.deficit_identity
#check Moments.StressFrame.nonpositive

-- Link to Lemma 5.1, the variation and the equality case
#check Moments.Indexed.strict_polygon
#check Moments.disk_stress_nonpos
#check Moments.Indexed.corners_straight
#check Moments.Indexed.corners_clear
#check Moments.Indexed.tau_single
#check Moments.Indexed.routed_agrees
#print Moments.FixedSides
#print Moments.AgreesOnDiagonals
#print Moments.weightedEnergy
#check Moments.variation_identity
#check Moments.energy_le
#check Moments.routed_energy_le
#check Moments.routed_energy_eq_iff
#check Moments.no_shorter_diagonal
#check Moments.SquareCheck.exact_form
#check Moments.SquareCheck.shorter_at_equal_energy

-- StressPairing.lean
#print axioms Moments.Equilibrium.first
#print axioms Moments.Equilibrium.second
#print axioms Moments.Balanced.linear
#print axioms Moments.fold_pairs
#print axioms Moments.Balanced.pairing_zero
#print axioms Moments.Balanced.form_zero

-- FanCoordinates.lean
#print axioms Moments.StrictPolygon.fan
#print axioms Moments.edge_linear
#print axioms Moments.Equilibrium.edge_balanced
#print axioms Moments.Equilibrium.scale_balanced
#print axioms Moments.scale_origin
#print axioms Moments.SupportingFan.positive
#print axioms Moments.area_minor
#print axioms Moments.slope_minor
#print axioms Moments.IncreasingFromOne.lt
#print axioms Moments.SupportingFan.increasing
#print axioms Moments.SupportingFan.product
#print axioms Moments.SupportingFan.frame

-- SlopeEnergy.lean
#print axioms Moments.energy_step
#print axioms Moments.defect_next
#print axioms Moments.complete_square
#print axioms Moments.IncreasingFromOne.potential_mono
#print axioms Moments.secant_identity
#print axioms Moments.IncreasingFromOne.defect_nonneg
#print axioms Moments.IncreasingFromOne.cauchy
#print axioms Moments.IncreasingFromOne.affine_of_zero

-- StressCertificate.lean
#print axioms Moments.StressFrame.recover
#print axioms Moments.StressFrame.normalization
#print axioms Moments.StressFrame.cancellation
#print axioms Moments.StressFrame.cut_sum
#print axioms Moments.StressFrame.deficit_identity
#print axioms Moments.StressFrame.loss_nonneg
#print axioms Moments.StressFrame.nonpositive
#print axioms Moments.StressFrame.zero_defect

-- Lemma52.lean
#print axioms Moments.SupportingFan.stress_nonpos
#print axioms Moments.lemma_5_2
#print axioms Moments.AffineOnVertices.zero
#print axioms Moments.SupportingFan.affine_of_zero
#print axioms Moments.stress_zero_iff_affine
#print axioms Moments.stress_negative

-- SpokeOrder.lean
#print axioms Moments.four_rays
#print axioms Moments.sector_test
#print axioms Moments.sector_test_left
#print axioms Moments.Indexed.spoke_order
#print axioms Moments.Indexed.ordered_stars

-- FanConvexity.lean
#print axioms Moments.cycle_pos
#print axioms Moments.OrderedStars.interval
#print axioms Moments.Indexed.strict_polygon
#print axioms Moments.DiagonalLaw.nonneg
#print axioms Moments.disk_stress_nonpos

-- StressVariation.lean
#print axioms Moments.change_weights
#print axioms Moments.Equilibrium.variation
#print axioms Moments.variation_identity
#print axioms Moments.energy_le
#print axioms Moments.energy_eq_iff
#print axioms Moments.no_shorter_diagonal

-- StraightDiagonals.lean
#print axioms Moments.quad_meet
#print axioms Moments.leg_bound
#print axioms Moments.diagonal_straight

-- ConvexRoutes.lean
#print axioms Moments.Indexed.interval_straight
#print axioms Moments.Indexed.corners_straight
#print axioms Moments.Indexed.corners_clear

-- RoutedVariation.lean
#print axioms Moments.Clear.identify
#print axioms Moments.Indexed.tau_single
#print axioms Moments.Indexed.routed_agrees
#print axioms Moments.Indexed.intrinsic_energy
#print axioms Moments.routed_energy_le
#print axioms Moments.routed_energy_eq_iff

-- StressSquare.lean
#print axioms Moments.SquareCheck.indices
#print axioms Moments.SquareCheck.polygon
#print axioms Moments.SquareCheck.balanced
#print axioms Moments.SquareCheck.diagonals
#print axioms Moments.SquareCheck.check_sign
#print axioms Moments.SquareCheck.exact_form

-- RhombusCheck.lean
#print axioms Moments.SquareCheck.rhombus_strict
#print axioms Moments.SquareCheck.preserves_sides
#print axioms Moments.SquareCheck.same_diagonal_weights
#print axioms Moments.SquareCheck.equal_energy
#print axioms Moments.SquareCheck.diagonal_lengths
#print axioms Moments.SquareCheck.shorter_at_equal_energy
