import DescentTest
import GoodFamily
open UltrametricPotentials UltrametricPotentials.Moments

-- Descent on the existing intrinsic quotient
#print Flip.QuotientCoordinates
#print Flip.AbstractCoordinates.descend
#check Flip.AbstractCoordinates.descend_project
#check Flip.QuotientCoordinates.lipschitz
#print Flip.task_A3
#check Flip.quotientCoordinates_iff

-- The scalar version and limits on varying domains
#print Flip.QuotientWeights
#check Flip.task_A3_weights
#check Flip.quotientWeights_iff
#check Flip.QuotientWeights.bound
#check Flip.coordinateMap_iff_quotientWeights
#check Flip.task_A3_limit
#check Flip.task_A3_varying
#check Flip.QuotientCoordinates.solution
#check Flip.input_descent

-- Zero-length sides and an explicit flat limit
#check Flip.QuotientWeights.same_label
#check Flip.collapsed_rim_project
#check Flip.QuotientWeights.collapsed_rim
#check Flip.TraceTest.different_points
#check Flip.TraceTest.same_projection
#check Flip.TraceTest.closing_value
#check Flip.TraceTest.flat_midpoint
#check Flip.TraceTest.flat_wrong_traces
#check Flip.TraceTest.height_limit

-- Projection of compact pairs and the squared-distance image
#print Flip.Good
#print Flip.goodFamily
#check Flip.good_iff_field
#check Flip.good_input_iff
#check Flip.goodPlacements_image
#check Flip.goodFamily_compact
#print Flip.goodSquares
#print Flip.task_A4

-- FieldDescent.lean
#print axioms Moments.Flip.QuotientCoordinates
#print axioms Moments.Flip.AbstractCoordinates.descend
#print axioms Moments.Flip.AbstractCoordinates.descend_project
#print axioms Moments.Flip.AbstractCoordinates.descends
#print axioms Moments.Flip.QuotientCoordinates.pullback
#print axioms Moments.Flip.QuotientCoordinates.lipschitz
#print axioms Moments.Flip.QuotientCoordinates.continuous
#print axioms Moments.Flip.quotient_ext
#print axioms Moments.Flip.task_A3
#print axioms Moments.Flip.quotientCoordinates_iff

-- QuotientWeights.lean
#print axioms Moments.Flip.QuotientWeights
#print axioms Moments.Flip.QuotientWeights.pullback
#print axioms Moments.Flip.QuotientCoordinates.toWeights
#print axioms Moments.Flip.FaceWeights.descend
#print axioms Moments.Flip.FaceWeights.descend_project
#print axioms Moments.Flip.FaceWeights.descends
#print axioms Moments.Flip.task_A3_weights
#print axioms Moments.Flip.quotientWeights_iff
#print axioms Moments.Flip.QuotientWeights.lift
#print axioms Moments.Flip.QuotientWeights.toCoordinates
#print axioms Moments.Flip.QuotientWeights.bound
#print axioms Moments.Flip.QuotientWeights.continuous
#print axioms Moments.Flip.QuotientWeights.continuous_weight
#print axioms Moments.Flip.coordinateMap_iff_quotientWeights

-- LimitDescent.lean
#print axioms Moments.Flip.task_A3_limit
#print axioms Moments.Flip.task_A3_varying
#print axioms Moments.Flip.QuotientCoordinates.solution
#print axioms Moments.Flip.input_descent

-- CollapsedSides.lean
#print axioms Moments.Flip.projected_corners_eq
#print axioms Moments.Flip.QuotientWeights.same_label
#print axioms Moments.Flip.collapsed_rim_project
#print axioms Moments.Flip.QuotientWeights.collapsed_rim

-- DescentTest.lean
#print axioms Moments.Flip.TraceTest.secondCorner
#print axioms Moments.Flip.TraceTest.closingMid
#print axioms Moments.Flip.TraceTest.different_points
#print axioms Moments.Flip.TraceTest.same_projection
#print axioms Moments.Flip.TraceTest.field_at_zero
#print axioms Moments.Flip.TraceTest.onFlat
#print axioms Moments.Flip.TraceTest.flat_coordinates
#print axioms Moments.Flip.TraceTest.closing_value
#print axioms Moments.Flip.TraceTest.flat_midpoint
#print axioms Moments.Flip.TraceTest.flat_wrong_traces
#print axioms Moments.Flip.TraceTest.onHeight
#print axioms Moments.Flip.TraceTest.height_project
#print axioms Moments.Flip.TraceTest.height_valid
#print axioms Moments.Flip.TraceTest.height_limit

-- GoodFamily.lean
#print axioms Moments.Flip.Good
#print axioms Moments.Flip.good_iff_field
#print axioms Moments.Flip.good_iff_weights
#print axioms Moments.Flip.good_of_solution
#print axioms Moments.Flip.good_input_iff
#print axioms Moments.Flip.goodPlacements
#print axioms Moments.Flip.goodPlacements_image
#print axioms Moments.Flip.goodPlacements_compact
#print axioms Moments.Flip.goodFamily
#print axioms Moments.Flip.goodFamily_eq
#print axioms Moments.Flip.goodFamily_compact
#print axioms Moments.Flip.goodSquares
#print axioms Moments.Flip.task_A4
