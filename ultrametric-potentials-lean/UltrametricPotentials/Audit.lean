import PolygonMetric
import ZeroSumCheck
import AffineGradient
import TightSegment
import TriangleSharpness

open UltrametricPotentials

#print Theorem11
#print IsBottleneck
#print IsExtension
#print axioms exists_least_level
#print axioms bottleneck_iff_least
#print axioms exists_bottleneck_of_roots
#print axioms IsBottleneck.unique
#print axioms IsBottleneck.diagonal
#print axioms IsBottleneck.direct
#print axioms IsBottleneck.symmetric
#print axioms IsBottleneck.ultrametric
#print axioms IsBottleneck.positive
#print axioms IsBottleneck.eligible_iff
#print axioms IsExtension.at_site_potential
#print axioms IsExtension.segment_potential
#print axioms separate_goals
#print axioms nonnegative_root
#print axioms exists_unique_bottleneck
#print axioms eligible_iff_length
#print axioms cut_bound_iff
#print axioms theorem11_iff

-- Section 2
#print PositiveUltra
#print ProperPartition
#print height
#print parent
#print cutNorm
#print maxScore
#print score
#check cluster_partition_identity
#check equation_2_1
#check compatible_bound
#check simultaneous_iff_partitions
#check two_label_check

-- Clusters.lean
#print axioms IsBottleneck.toUltra
#print axioms PositiveUltra.nonneg
#print axioms PositiveUltra.far
#print axioms Cluster.nonempty
#print axioms PositiveUltra.singleton
#print axioms Cluster.recenter
#print axioms Cluster.nested
#print axioms Cluster.short
#print axioms height_max
#print axioms nearest_mem
#print axioms nearest_le
#print axioms Cluster.parent_ball
#print axioms Cluster.parent_spec
#print axioms Cluster.weight_le
#print axioms Cluster.weight_pos

-- Partitions.lean
#print axioms ProperPartition.unique
#print axioms ProperPartition.sum_blocks
#print axioms ProperPartition.score_nonneg
#print axioms singleton_outside
#print axioms singles_partition
#print axioms mem_uniformBlocks
#print axioms maximal_uniform_exists
#print axioms uniform_partition
#print axioms MaxUniform.bound
#print axioms pairing_on_block
#print axioms compatible_partition_bound

-- CutBlocks.lean
#print axioms nearest_nonneg
#print axioms nearest_eq
#print axioms signed_in
#print axioms signed_out
#print axioms signed_close
#print axioms signed_compatible
#print axioms Cluster.uniform_signed
#print axioms Cluster.signed_lower
#print axioms ProperPartition.sign_cut
#print axioms cut_exists
#print axioms ProperPartition.cut_bound

-- ClusterNorm.lean
#print axioms cutNorm_max
#print axioms maxScore_max
#print axioms le_cutNorm
#print axioms ProperPartition.le_maxScore
#print axioms cut_to_partition
#print axioms partition_to_cut
#print axioms cluster_partition_identity
#print axioms IsBottleneck.cluster_identity
#print axioms compatible_bound

-- NormConsequences.lean
#print axioms separation_min
#print axioms separation_pos
#print axioms singleton_weight
#print axioms cutNorm_lower
#print axioms cutNorm_nonneg
#print axioms cutNorm_eq_zero
#print axioms cutNorm_triangle
#print axioms cutNorm_homogeneous
#print axioms cutNorm_equidistant
#print axioms potential_difference
#print axioms difference_zero_sum
#print axioms simultaneous_iff_norm
#print axioms simultaneous_iff_partitions

-- Equation21.lean
#print axioms equation_2_1

-- ZeroSumCheck.lean
#print axioms two_label_check

-- Section 3
#print Tight.Edge
#print Tight.Face
#print Tight.inTriangle
#print Tight.barycentric
#print Tight.IsTriangleMap
#print Tight.Equilateral.constants
#check Tight.scaled_increment
#check Tight.gradient_bound
#check Tight.gradient_formula
#check Tight.Face.cut_gradient
#check Tight.Face.compatible_bound
#check Tight.tight_triangle
#check Tight.exists_triangle_map
#check Tight.Trace.isometry
#check Tight.Equilateral.sharp_example

-- TriangleGradient.lean
#print axioms Compatible.caps
#print axioms Compatible.diff_le
#print axioms signed_segment_bound
#print axioms Tight.altitude_lower
#print axioms Tight.altitude_pos
#print axioms Tight.base_sum_bound
#print axioms Tight.nonconstant_base
#print axioms Tight.scaled_increment
#print axioms Tight.gradient_certificate
#print axioms Tight.compatible_certificate
#print axioms Tight.gradient_bound
#print axioms Tight.displacement_bound

-- TriangleGeometry.lean
#print axioms Tight.edge_iff
#print axioms Tight.Edge.symm
#print axioms Tight.Face.rotate
#print axioms Tight.ordered_of_shortest
#print axioms Tight.cyclic_order
#print axioms Tight.orient_rotate
#print axioms Tight.place_rotate
#print axioms Tight.mix_rotate
#print axioms Tight.orient_identity
#print axioms Tight.ordered_area
#print axioms Tight.Face.nondegenerate
#print axioms Tight.place_distance
#print axioms Tight.ordered_distance
#print axioms Tight.pair_vertex
#print axioms Tight.pair_mix
#print axioms Tight.pair_increment
#print axioms Tight.ordered_bound
#print axioms Tight.ParametricBound.unrotate
#print axioms Tight.Face.parametric_bound

-- TriangleMap.lean
#print axioms Tight.coeff_place
#print axioms Tight.place_coeff
#print axioms Tight.barycentric_place
#print axioms Tight.barycentric_affine
#print axioms Tight.barycentric_vertices
#print axioms Tight.barycentric_edges
#print axioms Tight.sum_vertex
#print axioms Tight.barycentric_sum
#print axioms Tight.vertex_nonneg
#print axioms Tight.barycentric_nonneg
#print axioms Tight.barycentric_support
#print axioms Tight.Face.compatible_bound
#print axioms Tight.Face.cut_bound
#print axioms Tight.Face.norm_bound

-- TightTriangle.lean
#print axioms continuous_of_norm_bound
#print axioms Tight.Face.two_le
#print axioms Tight.tight_triangle
#print axioms Tight.exists_triangle_map
#print axioms Tight.bottleneck_triangle

-- AffineGradient.lean
#print axioms Tight.gradient_unique
#print axioms Tight.affine_gradient
#print axioms Tight.slope_squared
#print axioms Tight.gradient_formula
#print axioms Tight.ordered_gradient_bound
#print axioms Tight.gradient_rotate
#print axioms Tight.Face.cut_gradient

-- TightSegment.lean
#print axioms separating_cut
#print axioms pair_vertices
#print axioms cutNorm_vertices
#print axioms Tight.Trace.isometry

-- TriangleSharpness.lean
#print axioms Tight.Equilateral.ultra
#print axioms Tight.Equilateral.tight_face
#print axioms Tight.Equilateral.apex_inside
#print axioms Tight.Equilateral.mid_inside
#print axioms Tight.Equilateral.altitude
#print axioms Tight.Equilateral.first_unit
#print axioms Tight.Equilateral.cut_in
#print axioms Tight.Equilateral.cut_out
#print axioms Tight.Equilateral.oscillation
#print axioms Tight.Equilateral.sharp_constant
#print axioms Tight.Equilateral.sharp_example

-- Section 4
#print Intrinsic.CAT
#print Intrinsic.Development
#print Intrinsic.FlatCharts
#print Intrinsic.Cell
#print Intrinsic.Seam
#print Intrinsic.Assembly
#print Intrinsic.Opposite
#print Intrinsic.Mesh
#print Intrinsic.BrokenLine
#print Intrinsic.LengthMetric
#print Intrinsic.Separates
#print Intrinsic.FaceTree
#print Intrinsic.Polygon
#check Intrinsic.polygon_extension
#check Intrinsic.Piece.glue
#check Intrinsic.Mesh.charts
#check Intrinsic.radial_source
#check Intrinsic.active_comparison
#check Intrinsic.strict_descent
#check Intrinsic.one_point
#check Intrinsic.intrinsic_extension
#check Intrinsic.flat_extension
#check Intrinsic.disk_extension
#check Intrinsic.disk_extension_set

-- IntrinsicPlane.lean
#print axioms Intrinsic.sq_nn
#print axioms Intrinsic.dot_comm
#print axioms Intrinsic.dot_lin
#print axioms Intrinsic.sq_lin
#print axioms Intrinsic.sq_scale
#print axioms Intrinsic.dist_formula
#print axioms Intrinsic.dist_shift
#print axioms Intrinsic.dist_scale
#print axioms Intrinsic.det_sq
#print axioms Intrinsic.det_swap
#print axioms Intrinsic.det_left
#print axioms Intrinsic.det_right
#print axioms Intrinsic.lin_scale
#print axioms Intrinsic.lin_swap
#print axioms Intrinsic.lin_comp
#print axioms Intrinsic.dist_convex
#print axioms Intrinsic.chord_identity
#print axioms Intrinsic.zero_dist

-- RadialInduction.lean
#print axioms Intrinsic.Inside.flip
#print axioms Intrinsic.Support.flip
#print axioms Intrinsic.First.flip
#print axioms Intrinsic.first_exists
#print axioms Intrinsic.Support.child
#print axioms Intrinsic.area_child
#print axioms Intrinsic.radial_induction

-- IntrinsicCAT.lean
#print axioms Intrinsic.CAT.left
#print axioms Intrinsic.CAT.right
#print axioms Intrinsic.CAT.on_segment
#print axioms Intrinsic.CAT.nested
#print axioms Intrinsic.CAT.cn_to_short
#print axioms Intrinsic.CAT.contract
#print axioms Intrinsic.CAT.shorten
#print axioms Intrinsic.via_point

-- RadialComparison.lean
#print axioms Intrinsic.budget_split
#print axioms Intrinsic.Better.shrink
#print axioms Intrinsic.Better.combine
#print axioms Intrinsic.better_supported
#print axioms Intrinsic.supports_exist
#print axioms Intrinsic.active_comparison

-- IntrinsicSource.lean
#print axioms Intrinsic.Straight.symm
#print axioms Intrinsic.Development.shift
#print axioms Intrinsic.Ray.straight
#print axioms Intrinsic.Straight.radius
#print axioms Intrinsic.Between.param
#print axioms Intrinsic.developed_segment
#print axioms Intrinsic.radial_segment
#print axioms Intrinsic.visible_chord
#print axioms Intrinsic.first_ray

-- ChordSweep.lean
#print axioms Intrinsic.CAT.continuous_seg
#print axioms Intrinsic.continuous_dist_to
#print axioms Intrinsic.closed_zeros
#print axioms Intrinsic.Ray.open_free
#print axioms Intrinsic.sweep

-- RadialSource.lean
#print axioms Intrinsic.same_direction
#print axioms Intrinsic.split_ordered
#print axioms Intrinsic.radial_source
#print axioms Intrinsic.Radial.scale_up

-- DescentMoves.lean
#print axioms Intrinsic.tiny_affine
#print axioms Intrinsic.small_pos
#print axioms Intrinsic.common_scale
#print axioms Intrinsic.trial_ineq
#print axioms Intrinsic.trial_moves

-- CommonDescent.lean
#print axioms Intrinsic.mean_step
#print axioms Intrinsic.average_descent
#print axioms Intrinsic.strict_descent
#print axioms Intrinsic.restore_slack

-- IntrinsicOnePoint.lean
#print axioms Intrinsic.active_free
#print axioms Intrinsic.improve
#print axioms Intrinsic.continuous_maximum
#print axioms Intrinsic.one_point

-- IntrinsicExtension.lean
#print axioms Intrinsic.ShortGraph.single
#print axioms Intrinsic.maximal_graph
#print axioms Intrinsic.ShortGraph.add
#print axioms Intrinsic.maximal_total
#print axioms Intrinsic.extend_set
#print axioms Intrinsic.intrinsic_extension

-- LocalFlatness.lean
#print axioms Intrinsic.interior_max
#print axioms Intrinsic.max_rigidity
#print axioms Intrinsic.FlatCharts.bend

-- FlatDiskExtension.lean
#print axioms Intrinsic.plane_triangle
#print axioms Intrinsic.development_of_bends
#print axioms Intrinsic.FlatCharts.development
#print axioms Intrinsic.flat_extension
#print axioms Intrinsic.flat_extension_set

-- MetricPieces.lean
#print axioms Intrinsic.Seam.symm
#print axioms Intrinsic.At.swap
#print axioms Intrinsic.rev_unit
#print axioms Intrinsic.CN.reverse
#print axioms Intrinsic.Across.symm
#print axioms Intrinsic.At.zero
#print axioms Intrinsic.At.one
#print axioms Intrinsic.Piece.comparison
#print axioms Intrinsic.Cell.piece
#print axioms Intrinsic.Piece.toCAT

-- GluingSide.lean
#print axioms Intrinsic.Piece.transfer
#print axioms Intrinsic.Seam.across

-- Gluing.lean
#print axioms Intrinsic.Seam.at_crossing
#print axioms Intrinsic.Seam.partial
#print axioms Intrinsic.Seam.both
#print axioms Intrinsic.Seam.mixed
#print axioms Intrinsic.Piece.glue

-- DevelopedMesh.lean
#print axioms Intrinsic.Assembly.cover
#print axioms Intrinsic.Assembly.piece
#print axioms Intrinsic.Assembly.short
#print axioms Intrinsic.Mesh.short
#print axioms Intrinsic.Mesh.continuous
#print axioms Intrinsic.line_crossing

-- MeshCharts.lean
#print axioms Intrinsic.Mesh.lift_chord
#print axioms Intrinsic.Mesh.across_edge
#print axioms Intrinsic.Mesh.charts

-- DiskExtension.lean
#print axioms Intrinsic.disk_extension
#print axioms Intrinsic.disk_extension_set

-- PolygonMetric.lean
#print axioms Intrinsic.BrokenLine.bound
#print axioms Intrinsic.BrokenLine.cross
#print axioms Intrinsic.Separates.realize
#print axioms Intrinsic.FaceTree.assembly
#print axioms Intrinsic.Polygon.mesh
#print axioms Intrinsic.polygon_extension
