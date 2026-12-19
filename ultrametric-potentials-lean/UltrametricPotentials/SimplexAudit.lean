import SimplexProducts
open UltrametricPotentials UltrametricPotentials.Moments

-- Which space, which metric, and which product topology?
#print Flip.LabelMetric
#print Flip.MassVector
#check Flip.MassVector.distance
#print Flip.MassVector.coordinates
#print Flip.MassVector.ofCoordinates
#print Flip.MassVector.coordinateHomeomorph
#print Flip.MassVector.compactSpace
#print Flip.task_A1
#check Flip.MassVector.tendsto_iff_cuts
#check Flip.MassVector.tendsto_iff_coordinates
#check Flip.MassVector.subsequence
#check Flip.MassVector.maps_compact
#check Flip.MassVector.maps_tendsto_iff
#check Flip.MassVector.continuous_eval_weight
#check Flip.MassVector.continuous_eval_distance
#check Flip.fixed_ambient_compact

-- SimplexConvergence.lean
#print axioms Moments.Flip.MassVector.cut_distance_le
#print axioms Moments.Flip.MassVector.attaining_cut
#print axioms Moments.Flip.MassVector.continuous_cut
#print axioms Moments.Flip.MassVector.tendsto_iff_cuts
#print axioms Moments.Flip.MassVector.tendsto_of_coordinates
#print axioms Moments.Flip.MassVector.continuous_of_coordinates

-- SimplexCompact.lean
#print axioms Moments.Flip.MassVector.coordinates
#print axioms Moments.Flip.MassVector.coordinates_closed
#print axioms Moments.Flip.MassVector.coordinates_compact
#print axioms Moments.Flip.MassVector.ofCoordinates
#print axioms Moments.Flip.MassVector.continuous_ofCoordinates
#print axioms Moments.Flip.MassVector.coordinateHomeomorph
#print axioms Moments.Flip.MassVector.compactSpace
#print axioms Moments.Flip.MassVector.continuous_weights
#print axioms Moments.Flip.MassVector.continuous_weight
#print axioms Moments.Flip.MassVector.tendsto_iff_coordinates
#print axioms Moments.Flip.task_A1

-- SimplexProducts.lean
#print axioms Moments.Flip.MassVector.subsequence
#print axioms Moments.Flip.MassVector.maps_compact
#print axioms Moments.Flip.MassVector.maps_tendsto_iff
#print axioms Moments.Flip.MassVector.continuous_eval_weight
#print axioms Moments.Flip.MassVector.continuous_eval_distance
#print axioms Moments.Flip.fixed_ambient_compact
