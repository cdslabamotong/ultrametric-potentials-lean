import AdmissibilityChecks
import SeamDistance
open UltrametricPotentials UltrametricPotentials.Moments

-- Metric comparison on the actual quotients
#check Flip.Part.lift_walk
#check Flip.Part.distance_le
#check Flip.Part.corner_le
#print Flip.CutMetric
#print Flip.ReturnBound
#check Flip.CutMetric.no_shortcut
#check Flip.Division.left_isometry
#check Flip.Division.right_isometry
#print Flip.Division.acrossCost
#check Flip.Division.shortest_crossing
#check Flip.Division.distance_formula

-- Restriction and admissibility in both conventions
#print Flip.LowerTable
#print Flip.alongArc
#check Flip.Part.comparison
#check Flip.Part.lower_symbols
#check Flip.Part.local_tight_iff
#print Perturb.Within
#print Flip.arcCaps
#check Flip.Part.admissible
#check Flip.Division.seam_lengths
#check Flip.Division.tight_lengths
#check Flip.Division.tables
#check Flip.task_C2
#print Flip.Inherited
#check Flip.Division.inherit_bounds

-- Insertion, compact selection and the induction interface
#check Flip.Insertion.original_tables
#check Flip.Insertion.task_C2
#check Flip.selected_C2
#check Flip.selected_from_input
#print Flip.ChildInput
#check Flip.ChildInput.apply_cases
#check Flip.Division.inputs
#check Flip.selected_inputs

-- Exact tests
#check Flip.MetricCheck.divided
#check Flip.MetricCheck.cap_change
#check Flip.MetricCheck.pentagon
#check Flip.MetricCheck.overlap

-- SubdiskWalk.lean
#print axioms Moments.Flip.bound_by_walks
#print axioms Moments.Flip.Part.face_dist
#print axioms Moments.Flip.Part.map_face
#print axioms Moments.Flip.Part.lift_walk
#print axioms Moments.Flip.Part.distance_le
#print axioms Moments.Flip.Part.corner_le
#print axioms Moments.Flip.Part.base_length
#print axioms Moments.Flip.Part.closing_length

-- SeamShortcut.lean
#print axioms Moments.Flip.CutMetric.reached
#print axioms Moments.Flip.CutMetric.outside
#print axioms Moments.Flip.CutMetric.walk
#print axioms Moments.Flip.CutMetric.no_shortcut

-- SubdiskIsometry.lean
#print axioms Moments.Flip.Part.preimage_face
#print axioms Moments.Flip.Part.base_dist
#print axioms Moments.Flip.Part.parent_face
#print axioms Moments.Flip.Part.covered
#print axioms Moments.Flip.Part.cut_metric
#print axioms Moments.Flip.Part.isometry_of_cut
#print axioms Moments.Flip.Part.corner_eq
#print axioms Moments.Flip.Division.face_cases
#print axioms Moments.Flip.Division.left_isometry
#print axioms Moments.Flip.Division.right_isometry
#print axioms Moments.Flip.Division.crossing

-- SeamDistance.lean
#print axioms Moments.Flip.Division.via_edge
#print axioms Moments.Flip.Division.shortest_crossing
#print axioms Moments.Flip.Division.distance_formula

-- ArcBounds.lean
#print axioms Moments.Flip.mark_symm
#print axioms Moments.Flip.mark_self
#print axioms Moments.Flip.off_diagonal
#print axioms Moments.Flip.lower_of_within
#print axioms Moments.Flip.LowerTable.diagonal
#print axioms Moments.Flip.LowerTable.within
#print axioms Moments.Flip.LowerTable.transfer
#print axioms Moments.Flip.Insertion.lower
#print axioms Moments.Flip.Insertion.within
#print axioms Moments.Flip.Part.bound_index
#print axioms Moments.Flip.Part.restrict_ultra
#print axioms Moments.Flip.Part.comparison
#print axioms Moments.Flip.Part.lower
#print axioms Moments.Flip.Part.lower_symbols
#print axioms Moments.Flip.Part.local_tight_iff
#print axioms Moments.Flip.Part.arc_ends

-- ArcCaps.lean
#print axioms Moments.Flip.next_on_rim
#print axioms Moments.Flip.cap_on_rim
#print axioms Moments.Flip.Part.strict_lower
#print axioms Moments.Flip.Part.rim_identity
#print axioms Moments.Flip.Part.original_cap
#print axioms Moments.Flip.Part.new_cap
#print axioms Moments.Flip.Part.admissible
#print axioms Moments.Flip.Part.closing_tight

-- TightDivision.lean
#print axioms Moments.Flip.Division.parent_length
#print axioms Moments.Flip.Division.seam_lengths
#print axioms Moments.Flip.Division.tight_lengths
#print axioms Moments.Flip.Division.closing_tests
#print axioms Moments.Flip.Division.tables
#print axioms Moments.Flip.Division.inherited
#print axioms Moments.Flip.task_C2
#print axioms Moments.Flip.Division.inherit_bounds

-- SelectedDivision.lean
#print axioms Moments.Flip.along_same
#print axioms Moments.Flip.Insertion.original_tables
#print axioms Moments.Flip.Insertion.tight_after
#print axioms Moments.Flip.Insertion.task_C2
#print axioms Moments.Flip.Insertion.inherited
#print axioms Moments.Flip.selected_C2
#print axioms Moments.Flip.Inherited.full_lower
#print axioms Moments.Flip.selected_from_input

-- InductionBounds.lean
#print axioms Moments.Flip.Part.input
#print axioms Moments.Flip.Division.inputs
#print axioms Moments.Flip.ChildInput.apply_cases
#print axioms Moments.Flip.Inherited.inputs
#print axioms Moments.Flip.selected_inputs

-- AdmissibilityChecks.lean
#print axioms Moments.Flip.MetricCheck.convex
#print axioms Moments.Flip.MetricCheck.ultra
#print axioms Moments.Flip.MetricCheck.dist_eq
#print axioms Moments.Flip.MetricCheck.lower
#print axioms Moments.Flip.MetricCheck.tight
#print axioms Moments.Flip.MetricCheck.bounds
#print axioms Moments.Flip.MetricCheck.divided
#print axioms Moments.Flip.MetricCheck.cap_change
#print axioms Moments.Flip.MetricCheck.pentagon
#print axioms Moments.Flip.MetricCheck.overlap
