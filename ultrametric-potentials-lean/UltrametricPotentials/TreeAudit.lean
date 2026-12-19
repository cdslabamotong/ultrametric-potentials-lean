import TreeChecks
open UltrametricPotentials

-- Task E4 and its disk theorem interface
#print Assembly.Sheet
#print Assembly.CutSide
#print Assembly.Port
#print Assembly.CornerStep
#print Assembly.LocalWeights
#check Assembly.task_E4
#check Assembly.of_forest
#check Assembly.plane_disks
#check Assembly.component_coordinates

-- Construction and exact correspondence
#check Assembly.Piece.child
#check Assembly.Rooted.assemble
#check Assembly.number
#check Assembly.Sheet.occurrence
#check Assembly.Sheet.face
#check Assembly.Sheet.adj_iff
#check Assembly.Sheet.glue
#check Assembly.Sheet.rim_iff
#check Assembly.Sheet.rim_once
#check Assembly.Sheet.mark_iff
#check Assembly.Sheet.develop
#check Assembly.corner_lower
#check Assembly.Sheet.eligible_rim
#check Assembly.Sheet.coordinates

-- Tests
#check Assembly.singleton_disk
#check Assembly.square_seam
#check Assembly.repeated_corner

-- TreeBranches.lean
#print axioms Assembly.Via
#print axioms Assembly.Via.last
#print axioms Assembly.Piece
#print axioms Assembly.branch
#print axioms Assembly.mem_branch
#print axioms Assembly.branch_start
#print axioms Assembly.branch_sub
#print axioms Assembly.branch_smaller
#print axioms Assembly.branch_continue
#print axioms Assembly.Via.avoid
#print axioms Assembly.branch_unique
#print axioms Assembly.Piece.cover
#print axioms Assembly.Piece.outside
#print axioms Assembly.Piece.child
#print axioms Assembly.Piece.leaf
#print axioms Assembly.whole
#print axioms Assembly.leaf_exists

-- TreeSides.lean
#print axioms Assembly.Across
#print axioms Assembly.Free
#print axioms Assembly.Across.rev
#print axioms Assembly.Across.adj
#print axioms Assembly.Across.unique
#print axioms Assembly.Across.same
#print axioms Assembly.Rooted
#print axioms Assembly.Rooted.inside
#print axioms Assembly.Rooted.child
#print axioms Assembly.Rooted.apex
#print axioms Assembly.base_exists
#print axioms Assembly.root_component

-- TreeSlots.lean
#print axioms Assembly.slot
#print axioms Assembly.mem_slot
#print axioms Assembly.slot_branch
#print axioms Assembly.slot_empty
#print axioms Assembly.root_out
#print axioms Assembly.slots_disjoint
#print axioms Assembly.Rooted.partition
#print axioms Assembly.Rooted.count

-- TreeArms.lean
#print axioms Assembly.CutSide
#print axioms Assembly.Free.cut
#print axioms Assembly.Across.sewn
#print axioms Assembly.MatchesSide
#print axioms Assembly.Stitched
#print axioms Assembly.sites
#print axioms Assembly.sites_injective
#print axioms Assembly.Built
#print axioms Assembly.empty_arm
#print axioms Assembly.Rooted.assemble

-- TreeNumbering.lean
#print axioms Assembly.Port
#print axioms Assembly.Directed
#print axioms Assembly.Port.ends
#print axioms Assembly.Port.root
#print axioms Assembly.Directed.mono
#print axioms Assembly.no_reverse_rim
#print axioms Assembly.numbered_base
#print axioms Assembly.numbered_size
#print axioms Assembly.Sheet
#print axioms Assembly.number

-- TreeSeams.lean
#print axioms Assembly.DoneSide
#print axioms Assembly.DoneSide.mono
#print axioms Assembly.child_ok
#print axioms Assembly.nonempty_arm
#print axioms Assembly.classify
#print axioms Assembly.Sheet.classify

-- TreeCorrespondence.lean
#print axioms Assembly.Sheet.face
#print axioms Assembly.Sheet.occurrence
#print axioms Assembly.labels
#print axioms Assembly.Sheet.left
#print axioms Assembly.Sheet.lift_side
#print axioms Assembly.Sheet.rim_iff
#print axioms Assembly.Sheet.glue
#print axioms Assembly.Sheet.pair
#print axioms Assembly.Sheet.adj_iff

-- TreeGeometry.lean
#print axioms Assembly.Sheet.model
#print axioms Assembly.Sheet.separate
#print axioms Assembly.Sheet.develop
#print axioms Assembly.site_length
#print axioms Assembly.corner_lower
#print axioms Assembly.Sheet.eligible_rim

-- TreeCorners.lean
#print axioms Assembly.CornerStep
#print axioms Assembly.fixed_index
#print axioms Assembly.Fan
#print axioms Assembly.follow_base
#print axioms Assembly.corner_fan
#print axioms Assembly.Sheet.corner_iff
#print axioms Assembly.Sheet.mark_iff
#print axioms Assembly.rim_directed
#print axioms Assembly.Sheet.side_unique
#print axioms Assembly.Sheet.rim_once

-- TreeAssembly.lean
#print axioms Assembly.of_forest
#print axioms Assembly.task_E4
#print axioms Assembly.plane_disks
#print axioms Assembly.LocalWeights
#print axioms Assembly.Sheet.coordinates
#print axioms Assembly.component_coordinates

-- TreeChecks.lean
#print axioms Assembly.singleton_disk
#print axioms Assembly.square_seam
#print axioms Assembly.slit
#print axioms Assembly.repeatSite
#print axioms Assembly.slit_positive
#print axioms Assembly.slitDisk
#print axioms Assembly.repeated_corner
