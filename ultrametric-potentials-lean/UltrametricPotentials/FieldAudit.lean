import MovingTraceTest
open UltrametricPotentials UltrametricPotentials.Moments

-- The underlying set and its topology
#check Flip.fixed_ambient_compact
#print Flip.inputSides
#print Flip.rimPoint
#print Flip.AbstractCoordinates
#print Flip.fieldPairs
#check Flip.closed_distance_test
#check Flip.closed_value_test
#check Flip.abstractCoordinates_closed
#print Flip.task_A2
#check Flip.fieldPairs_compact
#check Flip.fieldPairs_limit

-- The signed-cut version and its coordinatewise limit
#print Flip.FaceWeights
#check Flip.AbstractCoordinates.toWeights
#check Flip.FaceWeights.toAbstract
#check Flip.weightPairs_image
#check Flip.weightPairs_closed
#check Flip.task_A2_pointwise
#check Flip.FaceWeights.eq_of_zero

-- The prescribed set is fixed at the input disk
#check Flip.inputSides_tight
#check Flip.solution_to_field
#check Flip.CoordinateMap.fixed_traces
#check Flip.inputPairs_compact

-- Exact counterexample for the alternative that updates the trace set
#print Flip.TraceTest.profile
#print Flip.TraceTest.movingPairs
#check Flip.TraceTest.input_tight
#check Flip.TraceTest.new_tight
#check Flip.TraceTest.midpoint
#check Flip.TraceTest.moving_not_closed
#check Flip.TraceTest.fixed_limit

-- FixedSideData.lean
#print axioms Moments.Flip.rim_in_domain
#print axioms Moments.Flip.rimPoint
#print axioms Moments.Flip.rimPoint_start
#print axioms Moments.Flip.rimPoint_end
#print axioms Moments.Flip.inputSides
#print axioms Moments.Flip.FaceField
#print axioms Moments.Flip.FieldPair
#print axioms Moments.Flip.AbstractCoordinates
#print axioms Moments.Flip.fieldPairs

-- ClosedFields.lean
#print axioms Moments.Flip.closed_forall_test
#print axioms Moments.Flip.closed_distance_test
#print axioms Moments.Flip.closed_value_test
#print axioms Moments.Flip.abstractCoordinates_closed
#print axioms Moments.Flip.task_A2
#print axioms Moments.Flip.fieldPairs_compact

-- FieldWeights.lean
#print axioms Moments.Flip.FaceWeights
#print axioms Moments.Flip.AbstractCoordinates.toWeights
#print axioms Moments.Flip.FaceWeights.lift
#print axioms Moments.Flip.FaceWeights.toAbstract
#print axioms Moments.Flip.FaceWeights.bound
#print axioms Moments.Flip.weightPairs
#print axioms Moments.Flip.readWeights
#print axioms Moments.Flip.continuous_readWeights
#print axioms Moments.Flip.weightPairs_image
#print axioms Moments.Flip.weightPairs_compact
#print axioms Moments.Flip.weightPairs_closed

-- FieldLimits.lean
#print axioms Moments.Flip.AbstractCoordinates.of_tendsto
#print axioms Moments.Flip.fieldPairs_limit
#print axioms Moments.Flip.task_A2_pointwise
#print axioms Moments.Flip.AbstractCoordinates.eq_of_zero
#print axioms Moments.Flip.FaceWeights.eq_of_zero

-- InputTraces.lean
#print axioms Moments.Flip.inputCaps
#print axioms Moments.Flip.inputSides_tight
#print axioms Moments.Flip.solution_to_field
#print axioms Moments.Flip.CoordinateMap.fixed_traces
#print axioms Moments.Flip.inputPairs_compact

-- TraceProfile.lean
#print axioms Moments.Flip.TraceTest.profile
#print axioms Moments.Flip.TraceTest.profile_range
#print axioms Moments.Flip.TraceTest.profile_lip
#print axioms Moments.Flip.TraceTest.pattern
#print axioms Moments.Flip.TraceTest.colors
#print axioms Moments.Flip.TraceTest.horizontal
#print axioms Moments.Flip.TraceTest.horizontal_eq
#print axioms Moments.Flip.TraceTest.horizontal_le
#print axioms Moments.Flip.TraceTest.field
#print axioms Moments.Flip.TraceTest.short
#print axioms Moments.Flip.TraceTest.at_corner
#print axioms Moments.Flip.TraceTest.horizontal_rim
#print axioms Moments.Flip.TraceTest.first_trace

-- NewTightSide.lean
#print axioms Moments.Flip.TraceTest.input
#print axioms Moments.Flip.TraceTest.tightAt
#print axioms Moments.Flip.TraceTest.input_admissible
#print axioms Moments.Flip.TraceTest.tight_positive
#print axioms Moments.Flip.TraceTest.input_tight
#print axioms Moments.Flip.TraceTest.new_tight
#print axioms Moments.Flip.TraceTest.midpoint

-- MovingTraceTest.lean
#print axioms Moments.Flip.TraceTest.path
#print axioms Moments.Flip.TraceTest.movingPairs
#print axioms Moments.Flip.TraceTest.path_continuous
#print axioms Moments.Flip.TraceTest.fixed_valid
#print axioms Moments.Flip.TraceTest.moving_valid
#print axioms Moments.Flip.TraceTest.moving_invalid
#print axioms Moments.Flip.TraceTest.moving_not_closed
#print axioms Moments.Flip.TraceTest.fixed_limit
