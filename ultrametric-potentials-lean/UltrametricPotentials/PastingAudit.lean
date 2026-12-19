import PastingChecks
import SelectedCoordinates
open UltrametricPotentials UltrametricPotentials.Moments

-- Specified maps, meeting on the entire material seam
#print Flip.Realizes
#check Flip.Part.closing_trace
#check Flip.Part.base_trace
#check Flip.Division.seam_agreement
#check Flip.Division.compatible
#print Flip.Division.Pastes
#check Flip.Division.paste_exists
#check Flip.Division.across_bound
#check Flip.Division.paste_lipschitz
#check Flip.Division.realizes_paste
#check Flip.task_C3

-- Global statements and transport back over insertion
#check Flip.Division.glue
#check Flip.Division.glue_cases
#check Flip.glue_tight
#print Flip.Insertion.SameRim
#check Flip.Insertion.transfer_rim
#check Flip.Insertion.pullback
#check Flip.Insertion.glue_cases
#check Flip.selected_glue

-- The same label set and probability simplex throughout
#print Flip.LabelMetric
#print Flip.MassVector
#check Flip.MassVector.distance
#check Flip.MassVector.dist_atom
#check Flip.MassVector.blend_speed
#print Flip.diskK
#print Flip.lineWeights
#print Flip.cutValue
#print Flip.CoordinateMap
#check Flip.CoordinateMap.bound
#check Flip.CoordinateMap.continuous
#check Flip.CoordinateMap.realizes
#check Flip.Realizes.coordinates
#check Flip.glue_coordinates
#check Flip.Insertion.glue_coordinates
#print Flip.SmallerCoordinates
#check Flip.selected_coordinates

-- A nonconstant example with explicit child solutions
#check Flip.TwoLabel.extend
#check Flip.TwoLabel.construct
#check Flip.TwoLabel.quadrilateral

-- SeamTraces.lean
#print axioms Moments.Flip.solution_iff
#print axioms Moments.Flip.unit_reverse
#print axioms Moments.Flip.Part.at_local
#print axioms Moments.Flip.Part.bound_local
#print axioms Moments.Flip.Part.closing_trace
#print axioms Moments.Flip.Part.base_trace
#print axioms Moments.Flip.Division.seam_agreement
#print axioms Moments.Flip.Division.compatible

-- PastedMap.lean
#print axioms Moments.Flip.Division.cases_point
#print axioms Moments.Flip.Division.paste_exists
#print axioms Moments.Flip.Division.paste_unique
#print axioms Moments.Flip.Division.across_bound
#print axioms Moments.Flip.Division.paste_lipschitz
#print axioms Moments.Flip.Division.seam_trace

-- OuterTraces.lean
#print axioms Moments.Flip.chain_origin
#print axioms Moments.Flip.rim_mem
#print axioms Moments.Flip.Division.outer_side
#print axioms Moments.Flip.Part.chain_point
#print axioms Moments.Flip.Part.chain_data
#print axioms Moments.Flip.Division.outer_data
#print axioms Moments.Flip.Division.realizes_paste

-- GlueDivision.lean
#print axioms Moments.Flip.task_C3
#print axioms Moments.Flip.Division.glue
#print axioms Moments.Flip.Division.glue_cases
#print axioms Moments.Flip.glue_tight

-- RimTransfer.lean
#print axioms Moments.Flip.chart_of_map
#print axioms Moments.Flip.Insertion.transfer_rim

-- InsertionGluing.lean
#print axioms Moments.Flip.Insertion.pullback
#print axioms Moments.Flip.Insertion.glue_cases
#print axioms Moments.Flip.selected_glue

-- SimplexMetric.lean
#print axioms Moments.Flip.MassVector.ext
#print axioms Moments.Flip.MassVector.diff_sum
#print axioms Moments.Flip.MassVector.distance
#print axioms Moments.Flip.MassVector.dist_atom
#print axioms Moments.Flip.MassVector.blend_apply
#print axioms Moments.Flip.MassVector.blend_speed

-- DiskCoordinates.lean
#print axioms Moments.Flip.diskK_pos
#print axioms Moments.Flip.cut_diff
#print axioms Moments.Flip.CoordinateMap.bound
#print axioms Moments.Flip.CoordinateMap.continuous
#print axioms Moments.Flip.CoordinateMap.realizes
#print axioms Moments.Flip.Realizes.coordinates

-- CoordinateGluing.lean
#print axioms Moments.Flip.glue_coordinates
#print axioms Moments.Flip.Insertion.glue_coordinates

-- BinaryInterval.lean
#print axioms Moments.Flip.TwoLabel.interval
#print axioms Moments.Flip.TwoLabel.span
#print axioms Moments.Flip.TwoLabel.extend

-- BinaryEdges.lean
#print axioms Moments.Flip.TwoLabel.side_data
#print axioms Moments.Flip.TwoLabel.side_lengths
#print axioms Moments.Flip.TwoLabel.forced
#print axioms Moments.Flip.TwoLabel.tight_affine

-- BinaryMaps.lean
#print axioms Moments.Flip.TwoLabel.vector_bit
#print axioms Moments.Flip.TwoLabel.vector_dist
#print axioms Moments.Flip.TwoLabel.vector_affine
#print axioms Moments.Flip.TwoLabel.one_le_K
#print axioms Moments.Flip.TwoLabel.construct

-- PastingChecks.lean
#print axioms Moments.Flip.TwoLabel.valid
#print axioms Moments.Flip.TwoLabel.diagonal
#print axioms Moments.Flip.TwoLabel.closing
#print axioms Moments.Flip.TwoLabel.quadrilateral

-- SelectedCoordinates.lean
#print axioms Moments.Flip.occurrence_ultra
#print axioms Moments.Flip.occurrence_index
#print axioms Moments.Flip.selected_coordinates
