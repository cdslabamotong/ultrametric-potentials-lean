import SplitExamples
open UltrametricPotentials UltrametricPotentials.Moments

-- Actual hypotheses of the division theorem
#print Realize.Link
#print Flip.InnerEdge
#print Flip.around
#print Flip.visit
#print Flip.Piece
#print Flip.Part
#print Flip.Division
#check Flip.task_C1
#check Flip.Insertion.divide
#check Flip.split_visible
#check Flip.selected_split

-- Corner counts, orientation and the partition
#check Flip.Division.counts
#check Flip.Piece.numbering
#check Flip.Piece.endpoints
#check Flip.Division.sides
#check Flip.Division.partition
#check Flip.Decomposition.incident

-- The two material regions
#check Flip.Part.homeo
#check Flip.Part.homeo_val
#check Flip.Part.on_tile
#check Flip.Part.develop
#check Flip.Part.mark
#check Flip.Division.regions
#check Flip.Part.seam
#check Flip.Division.seam

-- Boundary exclusions and exact examples
#check Flip.SplitCheck.excludes_sides
#check Flip.SplitCheck.two_triangles
#check Flip.SplitCheck.pentagon_split
#check Flip.SplitCheck.pentagon_perimeters
#check Flip.SplitCheck.overlap_split

-- SplitRim.lean
#print axioms Moments.Flip.around_bound
#print axioms Moments.Flip.visit_val
#print axioms Moments.Flip.visit_zero
#print axioms Moments.Flip.visit_inj
#print axioms Moments.Flip.visit_left
#print axioms Moments.Flip.visit_right
#print axioms Moments.Flip.word_join
#print axioms Moments.Flip.word_forward
#print axioms Moments.Flip.word_return
#print axioms Moments.Flip.arc_rotation
#print axioms Moments.Flip.split_at_unique

-- SplitCode.lean
#print axioms Moments.Flip.InnerEdge.expose
#print axioms Moments.Flip.word_head
#print axioms Moments.Flip.cut_words
#print axioms Moments.Flip.make_piece
#print axioms Moments.Flip.split_edge

-- SplitFaces.lean
#print axioms Moments.Flip.read_code
#print axioms Moments.Flip.Piece.panels_read
#print axioms Moments.Flip.Decomposition.cover
#print axioms Moments.Flip.arc_corner
#print axioms Moments.Flip.arc_limits
#print axioms Moments.Flip.return_limits
#print axioms Moments.Flip.Decomposition.common
#print axioms Moments.Flip.Decomposition.disjoint
#print axioms Moments.Flip.Piece.base
#print axioms Moments.Flip.Decomposition.incident

-- SplitBoundary.lean
#print axioms Moments.Flip.visit_step
#print axioms Moments.Flip.chain_map
#print axioms Moments.Flip.perimeter_map
#print axioms Moments.Flip.Piece.numbering
#print axioms Moments.Flip.Piece.endpoints
#print axioms Moments.Flip.Piece.closing
#print axioms Moments.Flip.relabel_sides
#print axioms Moments.Flip.Decomposition.boundary
#print axioms Moments.Flip.Decomposition.closing

-- SplitCoordinates.lean
#print axioms Moments.Flip.spread_continuous
#print axioms Moments.Flip.spread_zero
#print axioms Moments.Flip.Piece.inject
#print axioms Moments.Flip.Piece.spread_at
#print axioms Moments.Flip.Piece.gather_spread
#print axioms Moments.Flip.Piece.spread_gather
#print axioms Moments.Flip.Piece.spread_simplex
#print axioms Moments.Flip.Piece.gather_simplex
#print axioms Moments.Flip.Piece.spread_domain
#print axioms Moments.Flip.Piece.gather_domain
#print axioms Moments.Flip.Piece.spread_sum
#print axioms Moments.Flip.Piece.spread_position
#print axioms Moments.Flip.Piece.spread_corner

-- SplitRegions.lean
#print axioms Moments.Flip.Part.in_parent
#print axioms Moments.Flip.Part.read_embed
#print axioms Moments.Flip.Part.injective
#print axioms Moments.Flip.Part.range
#print axioms Moments.Flip.Part.continuous
#print axioms Moments.Flip.Part.closed
#print axioms Moments.Flip.Part.bijective
#print axioms Moments.Flip.Part.homeo_val
#print axioms Moments.Flip.Part.develop
#print axioms Moments.Flip.Part.mark
#print axioms Moments.Flip.Part.on_tile

-- SplitSeam.lean
#print axioms Moments.Flip.spread_edge
#print axioms Moments.Flip.reverse_point
#print axioms Moments.Flip.Part.seam
#print axioms Moments.Flip.Decomposition.parts
#print axioms Moments.Flip.Decomposition.regions
#print axioms Moments.Flip.Decomposition.intersection
#print axioms Moments.Flip.Decomposition.seam_iff

-- SplitDiagonal.lean
#print axioms Moments.Flip.Division.decomposition
#print axioms Moments.Flip.Division.counts
#print axioms Moments.Flip.Division.partition
#print axioms Moments.Flip.Division.regions
#print axioms Moments.Flip.Division.seam
#print axioms Moments.Flip.Division.sides
#print axioms Moments.Flip.task_C1
#print axioms Moments.Flip.Insertion.divide
#print axioms Moments.Flip.split_visible
#print axioms Moments.Flip.selected_split

-- SplitExamples.lean
#print axioms Moments.Flip.SplitCheck.excludes_sides
#print axioms Moments.Flip.SplitCheck.two_triangles
#print axioms Moments.Flip.SplitCheck.pentagon_split
#print axioms Moments.Flip.SplitCheck.pentagon_perimeters
#print axioms Moments.Flip.SplitCheck.overlap_split
