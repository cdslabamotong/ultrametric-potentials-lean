import LineChecks
open UltrametricPotentials

-- Original statement, then the proof and its ordinary length form
#print distSq
#print Reach
#print IsBottleneck
#print Eligible
#print Cut
#print signed
#print potential
#print ContinuousCoordinates
#print IsExtension
#print Theorem11
#print theorem11
#check theorem11_fixed
#check theorem11_explicit

-- Precise reduction and collinear result
#print Hull.CollinearHull
#check Hull.theorem11_iff_collinear_hull
#check Collinear.task_E7
#print Collinear.Gap
#check Collinear.eligible_iff_gap
#check Collinear.gap_cover
#check Collinear.Value.unique
#check Collinear.gap_interpolation
#check Collinear.interval_isometry
#check Collinear.hull_nonexpanding
#check Collinear.hull_unique
#check Collinear.full_extension
#check Collinear.plane_nonexpanding
#check Collinear.simultaneous
#check Collinear.gap_saturation

-- Concrete checks
#check Collinear.two_sites
#check Collinear.vertical_gaps
#check Collinear.vertical_projection
#check Collinear.vertical_extension

-- LineGaps.lean
#print axioms Collinear.Gap
#print axioms Collinear.flat
#print axioms Collinear.scale_distance
#print axioms Collinear.parameter_inj
#print axioms Collinear.axis
#print axioms Collinear.Gap.eligible
#print axioms Collinear.eligible_iff_gap
#print axioms Collinear.gap_length

-- LineCover.lean
#print axioms Collinear.extremes
#print axioms Collinear.bracket
#print axioms Collinear.crosses
#print axioms Collinear.eligible_cover
#print axioms Collinear.gap_cover

-- LineValues.lean
#print axioms Collinear.Value
#print axioms Collinear.Value.at_site
#print axioms Collinear.same_pair
#print axioms Collinear.Value.unique
#print axioms Collinear.Value.probability
#print axioms Collinear.affine
#print axioms Collinear.Value.read
#print axioms Collinear.affine_trace
#print axioms Collinear.affine_value

-- LineBounds.lean
#print axioms Collinear.segment_closed
#print axioms Collinear.interval_isometry
#print axioms Collinear.hull_nonexpanding
#print axioms Collinear.on_hull
#print axioms Collinear.hull_unique

-- LineExtension.lean
#print axioms Collinear.extend
#print axioms Collinear.full_extension
#print axioms Collinear.agrees
#print axioms Collinear.gap_interpolation
#print axioms Collinear.plane_nonexpanding
#print axioms Collinear.simultaneous
#print axioms Collinear.gap_saturation
#print axioms Collinear.task_E7

-- Theorem11Proof.lean
#print axioms theorem11
#print axioms theorem11_fixed
#print axioms IsExtension.continuous_map
#print axioms IsExtension.ordinary_cut
#print axioms theorem11_explicit

-- LineChecks.lean
#print axioms Collinear.two_sites
#print axioms Collinear.vertical
#print axioms Collinear.vertical_inj
#print axioms Collinear.vertical_flat
#print axioms Collinear.vertical_gaps
#print axioms Collinear.vertical_projection
#print axioms Collinear.vertical_extension
