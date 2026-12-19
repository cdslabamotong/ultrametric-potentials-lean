import BendPentagon
open UltrametricPotentials UltrametricPotentials.Moments

-- From a missing visible diagonal to a strictly decreasing flip
#print VisibleDiagonal
#print Realize.Link
#print Flip.Missing
#print Flip.traceAt
#print Flip.CrossAt
#print Flip.Gap
#print Flip.profile
#print Flip.BendAt
#check Flip.Missing.transverse
#check Flip.Missing.ordered
#check Flip.Missing.at_ends
#check Flip.Missing.positive_crossing
#check Flip.Missing.peak
#check Flip.task_B_realized

-- Exposure by changes of cut, followed by one flip
#print Flip.Recut
#check Flip.expose_pair
#check Flip.task_B
#check Flip.task_B_disk

-- Return to the original numbering and finish the insertion
#check Flip.restore_code
#check Flip.Steps.table
#check Flip.visible_transfer
#print Flip.Insertion
#check Flip.insert_clear
#check Flip.insert_visible
#check Flip.Insertion.traces
#check Flip.selected_insertion

-- Exact example with a flat maximum
#print Flip.Pentagon.p
#check Flip.Pentagon.missing
#check Flip.Pentagon.crossings
#check Flip.Pentagon.plateau
#check Flip.Pentagon.first_bend
#check Flip.Pentagon.inserted

-- ChordTiles.lean
#print axioms Moments.Flip.Missing.bound
#print axioms Moments.Flip.Missing.clear
#print axioms Moments.Flip.Missing.distinct
#print axioms Moments.Flip.Missing.apart
#print axioms Moments.Flip.Missing.unmarked
#print axioms Moments.Flip.Missing.develop
#print axioms Moments.Flip.Missing.separate
#print axioms Moments.Flip.color_span
#print axioms Moments.Flip.endpoints_of_edge
#print axioms Moments.Flip.on_material_side
#print axioms Moments.Flip.Missing.transverse

-- ChordCrossings.lean
#print axioms Moments.Flip.Gap.one_tile
#print axioms Moments.Flip.two_zeros
#print axioms Moments.Flip.Missing.crossing_exists
#print axioms Moments.Flip.Missing.unique_time
#print axioms Moments.Flip.Missing.finite_crossings
#print axioms Moments.Flip.Missing.mem_knots
#print axioms Moments.Flip.Missing.unit
#print axioms Moments.Flip.Missing.ordered
#print axioms Moments.Flip.Missing.first_max

-- ChordHeight.lean
#print axioms Moments.Flip.lift_mark
#print axioms Moments.Flip.lift_tile
#print axioms Moments.Flip.facing
#print axioms Moments.Flip.Missing.at_ends
#print axioms Moments.Flip.Missing.affine_on
#print axioms Moments.Flip.Missing.positive_crossing

-- VisibleBend.lean
#print axioms Moments.Flip.affine_rises
#print axioms Moments.Flip.Missing.bend_at_peak
#print axioms Moments.Flip.Missing.peak
#print axioms Moments.Flip.task_B_realized

-- FaceRecut.lean
#print axioms Moments.Flip.Recut.steps
#print axioms Moments.Flip.Recut.cost
#print axioms Moments.Flip.Recut.pos
#print axioms Moments.Flip.Recut.simple
#print axioms Moments.Flip.Center.turn
#print axioms Moments.Flip.Center.pos
#print axioms Moments.Flip.triangles_focus
#print axioms Moments.Flip.Recut.same
#print axioms Moments.Flip.panel_center
#print axioms Moments.Flip.center_face

-- ExposePair.lean
#print axioms Moments.Flip.panel_symbol
#print axioms Moments.Flip.panel_at_base
#print axioms Moments.Flip.expose_pair
#print axioms Moments.Flip.code_panels
#print axioms Moments.Flip.code_positive
#print axioms Moments.Flip.code_rim
#print axioms Moments.Flip.code_simple
#print axioms Moments.Flip.code_face

-- VisibleFlip.lean
#print axioms Moments.Flip.index_inj
#print axioms Moments.Flip.strict_index
#print axioms Moments.Flip.outer_positive
#print axioms Moments.Flip.BendAt.indexed
#print axioms Moments.Flip.BendAt.expose
#print axioms Moments.Flip.task_B
#print axioms Moments.Flip.task_B_disk

-- RestoreNumbering.lean
#print axioms Moments.Flip.end_of_side
#print axioms Moments.Flip.restore_start
#print axioms Moments.Flip.same_start
#print axioms Moments.Flip.restore_code

-- FlipVisibility.lean
#print axioms Moments.Flip.Steps.table
#print axioms Moments.Flip.Steps.strict_faces
#print axioms Moments.Flip.clear_transfer
#print axioms Moments.Flip.visible_transfer
#print axioms Moments.Flip.missing_of_clear

-- InsertVisible.lean
#print axioms Moments.Flip.insert_clear
#print axioms Moments.Flip.insert_visible
#print axioms Moments.Flip.Insertion.traces
#print axioms Moments.Flip.selected_insertion

-- BendPentagon.lean
#print axioms Moments.Flip.Pentagon.convex
#print axioms Moments.Flip.Pentagon.straight
#print axioms Moments.Flip.Pentagon.missing
#print axioms Moments.Flip.Pentagon.where_face
#print axioms Moments.Flip.Pentagon.only_times
#print axioms Moments.Flip.Pentagon.gaps
#print axioms Moments.Flip.Pentagon.middle
#print axioms Moments.Flip.Pentagon.plateau
#print axioms Moments.Flip.Pentagon.crossings
#print axioms Moments.Flip.Pentagon.first_bend
#print axioms Moments.Flip.Pentagon.inserted
