import Lemma51
open UltrametricPotentials

-- Disk geometry, visibility and the stress hypotheses
#print Moments.Triangulation
#print Moments.Indexed
#print Moments.Equilibrium
#print Moments.Boundary
#print Moments.VisibleDiagonal
#print Moments.VisibleStress
#print Moments.Clear
#print Moments.DiagonalLaw
#print Moments.Supported
#print Moments.Chord
#print Moments.Exit
#print Moments.RoutePiece
#print Moments.coefficient
#print Moments.tau
#print Moments.routedStress
#print Moments.firstVariation
#print Moments.Stationary

-- What is being measured
#print Moments.Consecutive
#print Moments.fan
#print Moments.sector
#print Moments.cornerAngle
#print Moments.radians

-- Steps in the proof and both final statements
#check Moments.Indexed.visible_iff
#check Moments.Indexed.exit
#check Moments.Exit.signs
#check Moments.bad_spoke
#check Moments.Equilibrium.cut
#check Moments.moments_across_a_cut
#check Moments.intrinsic_moments
#check Moments.strict_turns
#check Moments.no_wrapping
#check Moments.incident_angle
#check Moments.tau_lower
#check Moments.routed_law
#check Moments.Stationary.equilibrium
#check Moments.clear_lemma_5_1
#check Moments.lemma_5_1
#check Moments.routed_lemma_5_1

-- MomentPlane.lean
#print axioms Moments.rotate
#print axioms Moments.flip
#print axioms Moments.flipRight
#print axioms Moments.repeatLeft
#print axioms Moments.repeatRight
#print axioms Moments.repeatPair
#print axioms Moments.along
#print axioms Moments.collinear
#print axioms Moments.blend
#print axioms Moments.blend'
#print axioms Moments.Meet.line
#print axioms Moments.Meet.right_neg
#print axioms Moments.Meet.left_pos
#print axioms Moments.Meet.from_face
#print axioms Moments.Meet.height

-- CutTriangulation.lean
#print axioms Moments.Chord.symm
#print axioms Moments.Exit.signs
#print axioms Moments.Chord.enter
#print axioms Moments.height_zero
#print axioms Moments.height_one
#print axioms Moments.Above.grow
#print axioms Moments.Above.fan

-- CutRay.lean
#print axioms Moments.axis_zero
#print axioms Moments.affine
#print axioms Moments.at_vertex
#print axioms Moments.stays_nonpos
#print axioms Moments.Hit.line
#print axioms Moments.Hit.endpoint
#print axioms Moments.Hit.closed
#print axioms Moments.Hit.interior
#print axioms Moments.next_hit
#print axioms Moments.branch

-- CutHistory.lean
#print axioms Moments.OnEdge.nonneg
#print axioms Moments.OnEdge.nonpos
#print axioms Moments.Hit.after
#print axioms Moments.History.start
#print axioms Moments.History.left
#print axioms Moments.History.right

-- CutExit.lean
#print axioms Moments.exit_exists
#print axioms Moments.bad_spoke

-- StressBalance.lean
#print axioms Moments.mem_vertices
#print axioms Moments.mem_arc
#print axioms Moments.Equilibrium.row
#print axioms Moments.Equilibrium.internal
#print axioms Moments.Equilibrium.cut
#print axioms Moments.BoundaryCut.term
#print axioms Moments.BoundaryCut.contradiction
#print axioms Moments.moments_across_a_cut

-- IndexedDisk.lean
#print axioms Moments.Clear.symm
#print axioms Moments.Clear.straight
#print axioms Moments.Indexed.edge_clear
#print axioms Moments.Indexed.shared_index
#print axioms Moments.change_cell

-- IntrinsicMoments.lean
#print axioms Moments.Clear.open_point
#print axioms Moments.Indexed.on_seam
#print axioms Moments.Indexed.exit
#print axioms Moments.Indexed.chord
#print axioms Moments.Indexed.supported
#print axioms Moments.intrinsic_moments

-- CyclicStress.lean
#print axioms Moments.shift_bound
#print axioms Moments.shift_sum
#print axioms Moments.Equilibrium.shifted
#print axioms Moments.DiagonalLaw.shifted
#print axioms Moments.all_spokes
#print axioms Moments.boundary_turn

-- CornerFan.lean
#print axioms Moments.mem_fan
#print axioms Moments.first_fan
#print axioms Moments.Consecutive.unique
#print axioms Moments.Consecutive.insert
#print axioms Moments.Consecutive.total
#print axioms Moments.Indexed.last_face
#print axioms Moments.Indexed.fan_positive

-- BoundaryOrder.lean
#print axioms Moments.adjacent.symm
#print axioms Moments.adjacent.ne
#print axioms Moments.shift_inj
#print axioms Moments.shift_surj
#print axioms Moments.turn_shift
#print axioms Moments.side
#print axioms Moments.Indexed.cofacial
#print axioms Moments.Indexed.noncross
#print axioms Moments.Indexed.outside
#print axioms Moments.Indexed.forward

-- Reroot.lean
#print axioms Moments.root_adjacent
#print axioms Moments.Indexed.reindexed
#print axioms Moments.strict_turns

-- FanTrigonometry.lean
#print axioms Moments.Direction.length
#print axioms Moments.Direction.unique
#print axioms Moments.Direction.positive_sin
#print axioms Moments.Direction.add
#print axioms Moments.angle_exists
#print axioms Moments.faceAngle_spec
#print axioms Moments.add_under_half

-- AngleSum.lean
#print axioms Moments.det_ray
#print axioms Moments.partial_sum
#print axioms Moments.no_wrapping
#print axioms Moments.all_angles

-- RoutedStress.lean
#print axioms Moments.RoutePiece.length
#print axioms Moments.mem_pairs
#print axioms Moments.own_coefficient
#print axioms Moments.tau_lower
#print axioms Moments.tau_zero
#print axioms Moments.routed_symm
#print axioms Moments.routed_law

-- FirstVariation.lean
#print axioms Moments.variation_eq
#print axioms Moments.Stationary.test
#print axioms Moments.Stationary.equilibrium

-- VisibleChord.lean
#print axioms Moments.Clear.prefix
#print axioms Moments.blend_strict
#print axioms Moments.Indexed.interpolate
#print axioms Moments.Indexed.cell_between
#print axioms Moments.Indexed.through_edge
#print axioms Moments.Indexed.approach_side
#print axioms Moments.Indexed.avoids_base
#print axioms Moments.Indexed.visible_iff
#print axioms Moments.Indexed.visible_stress_iff

-- Lemma51.lean
#print axioms Moments.radians
#print axioms Moments.radians_spec
#print axioms Moments.incident_angle
#print axioms Moments.clear_lemma_5_1
#print axioms Moments.lemma_5_1
#print axioms Moments.routed_lemma_5_1
