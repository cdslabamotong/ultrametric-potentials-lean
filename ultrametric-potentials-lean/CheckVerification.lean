import SquareExact
import VerificationConsequences
import MSTThresholdPaths
import EveryMinimizer
import FanSixExample
import WExamples
import TransportObstruction
import PolygonComparison
import Coloring
import DiskExtension
import IntrinsicExtension
import TriangleSharpness
import VisibleBend

/-! Draft 22. Types for the correspondence review and axiom reports for every new theorem. -/
#check UltrametricPotentials.theorem11
#check UltrametricPotentials.theorem11_explicit
#check UltrametricPotentials.Tight.Equilateral.sharp_example
#check UltrametricPotentials.Tight.tight_triangle
#check UltrametricPotentials.cluster_partition_identity
#check UltrametricPotentials.compatible_bound
#check UltrametricPotentials.Diameter.bounded
#check UltrametricPotentials.Transport.proposition_2_4
#check UltrametricPotentials.Transport.strict_gap
#check UltrametricPotentials.Coloring.simultaneous
#check UltrametricPotentials.Coloring.pushforward
#check UltrametricPotentials.Moments.Flip.disk_coordinates
#check UltrametricPotentials.Intrinsic.disk_extension_set
#check UltrametricPotentials.Intrinsic.intrinsic_extension
#check UltrametricPotentials.Wolenski.corollary_4_2
#check UltrametricPotentials.Wolenski.conjecture_1_2
#check UltrametricPotentials.Wolenski.conjecture_3_31
#check UltrametricPotentials.Wolenski.comparison_map
#check UltrametricPotentials.Intrinsic.OrderFree.full_map
#check UltrametricPotentials.Moments.Flip.insert_visible
#check UltrametricPotentials.Moments.Flip.Insertion.traces
#check UltrametricPotentials.Moments.Flip.task_A
#check UltrametricPotentials.Moments.Flip.task_A_realized
#check UltrametricPotentials.Moments.Flip.task_A_disk
#check UltrametricPotentials.Moments.Flip.Missing.ordered
#check UltrametricPotentials.Moments.Flip.Missing.positive_crossing
#check UltrametricPotentials.Moments.Flip.Missing.peak
#check UltrametricPotentials.Moments.Flip.task_B_realized
#check UltrametricPotentials.Moments.Flip.reachable_minimum
#check UltrametricPotentials.Moments.Flip.Division.left_isometry
#check UltrametricPotentials.Moments.Flip.Division.right_isometry
#check UltrametricPotentials.Moments.Flip.Division.distance_formula
#check UltrametricPotentials.Moments.Flip.task_C2
#check UltrametricPotentials.Moments.Flip.task_C3
#check UltrametricPotentials.Moments.Flip.glue_coordinates
#check UltrametricPotentials.Moments.Flip.Insertion.glue_coordinates
#check UltrametricPotentials.Moments.lemma_5_1
#check UltrametricPotentials.Moments.lemma_5_2
#check UltrametricPotentials.Moments.Flip.task_C
#check UltrametricPotentials.Network.mst_threshold
#check UltrametricPotentials.Network.plane_mst
#check UltrametricPotentials.Network.network_bound
#check UltrametricPotentials.Network.marked_segment
#check UltrametricPotentials.Network.gilbert_pollak
#check UltrametricPotentials.Network.steiner_ratio
#check UltrametricPotentials.Network.explicit_bound
#check UltrametricPotentials.Network.sharp
#check UltrametricPotentials.Network.Record.tight
#check UltrametricPotentials.Network.mst_record_eligible
#check UltrametricPotentials.Network.minimum_spanning_edge
#check UltrametricPotentials.Network.mst_edge_eligible
#check UltrametricPotentials.Network.Record.realize
#check UltrametricPotentials.Network.extend_record
#check UltrametricPotentials.Network.eligible_record
#check UltrametricPotentials.Network.eligible_in_mst
#check UltrametricPotentials.Network.eligible_iff_mst
#check UltrametricPotentials.Network.eligible_union
#check UltrametricPotentials.Network.spans_size
#check UltrametricPotentials.Network.IsMST.no_loop
#check UltrametricPotentials.Network.every_mst_edge
#check UltrametricPotentials.Network.eligible_iff_some_mst
#check UltrametricPotentials.Network.triangle_msts
#check UltrametricPotentials.Network.tied_eligible_can_be_absent
#check UltrametricPotentials.Moments.FanSix.r2
#check UltrametricPotentials.Moments.FanSix.rp
#check UltrametricPotentials.Moments.FanSix.face_data
#check UltrametricPotentials.Moments.FanSix.positive
#check UltrametricPotentials.Moments.FanSix.six_faces
#check UltrametricPotentials.Moments.FanSix.distinct_ends
#check UltrametricPotentials.Moments.FanSix.in_face_node
#check UltrametricPotentials.Moments.FanSix.on_face
#check UltrametricPotentials.Moments.FanSix.face_sq
#check UltrametricPotentials.Moments.FanSix.radial_unit
#check UltrametricPotentials.Moments.FanSix.rim_unit
#check UltrametricPotentials.Moments.FanSix.coeff_ok
#check UltrametricPotentials.Moments.FanSix.dual_bound
#check UltrametricPotentials.Moments.FanSix.test_apply
#check UltrametricPotentials.Moments.FanSix.test_step
#check UltrametricPotentials.Moments.FanSix.walk_bound
#check UltrametricPotentials.Moments.FanSix.lower
#check UltrametricPotentials.Moments.FanSix.chord_le
#check UltrametricPotentials.Moments.FanSix.far
#check UltrametricPotentials.Moments.FanSix.positive_target
#check UltrametricPotentials.Moments.FanSix.single
#check UltrametricPotentials.Moments.FanSix.target_dist
#check UltrametricPotentials.Moments.FanSix.target_region
#check UltrametricPotentials.Moments.FanSix.dev_image
#check UltrametricPotentials.Moments.FanSix.normSq
#check UltrametricPotentials.Moments.FanSix.targets
#check UltrametricPotentials.Moments.FanSix.centroid
#check UltrametricPotentials.Moments.FanSix.no_center
#check UltrametricPotentials.Moments.FanSix.pair_bounds
#check UltrametricPotentials.Moments.FanSix.increasing
#check UltrametricPotentials.Moments.FanSix.short
#check UltrametricPotentials.Moments.FanSix.in_A
#check UltrametricPotentials.Moments.FanSix.rim_mem
#check UltrametricPotentials.Moments.FanSix.idx_spec
#check UltrametricPotentials.Moments.FanSix.data_at
#check UltrametricPotentials.Moments.FanSix.data_short
#check UltrametricPotentials.Moments.FanSix.no_extension
#check UltrametricPotentials.Moments.FanSix.one_corner_obstruction
#check UltrametricPotentials.Operator.apply_T
#check UltrametricPotentials.Operator.at_site
#check UltrametricPotentials.Operator.on_segment
#check UltrametricPotentials.Operator.constants
#check UltrametricPotentials.Operator.convex_constraints
#check UltrametricPotentials.Operator.positive
#check UltrametricPotentials.Operator.monotone_data
#check UltrametricPotentials.Operator.on_signed
#check UltrametricPotentials.Operator.combination
#check UltrametricPotentials.Operator.abs_hull_bound
#check UltrametricPotentials.Operator.preserves_inequality
#check UltrametricPotentials.Operator.good_convex
#check UltrametricPotentials.Operator.convex_hull_bound
#check UltrametricPotentials.ScalarInfimum.triangle
#check UltrametricPotentials.ScalarInfimum.self
#check UltrametricPotentials.ScalarInfimum.exists_cost
#check UltrametricPotentials.ScalarInfimum.lower
#check UltrametricPotentials.ScalarInfimum.agrees
#check UltrametricPotentials.ScalarInfimum.one_side
#check UltrametricPotentials.ScalarInfimum.global_bound
#check UltrametricPotentials.Separate.signed_value
#check UltrametricPotentials.Separate.unit_table
#check UltrametricPotentials.Separate.bottle
#check UltrametricPotentials.Separate.side
#check UltrametricPotentials.Separate.formula
#check UltrametricPotentials.Separate.sum_potentials
#check UltrametricPotentials.Separate.far
#check UltrametricPotentials.Separate.outside
#check UltrametricPotentials.Separate.on_boundary
#check UltrametricPotentials.Separate.enlarged
#check UltrametricPotentials.Separate.separate_extensions
#check UltrametricPotentials.Network.penalizedCost_dom
#check UltrametricPotentials.Network.short_path_of_tight
#check UltrametricPotentials.Network.mst_components
#check UltrametricPotentials.Network.mst_iff_no_shorter_chain
#check UltrametricPotentials.Network.theorem11_mst
#check UltrametricPotentials.Network.sharp_mst_approximation
#check UltrametricPotentials.Moments.Flip.every_minimum_contains
#check UltrametricPotentials.SquareMixture.product_isometry
#check UltrametricPotentials.SquareMixture.diagonals
#check UltrametricPotentials.SquareMixture.sides_unit
#check UltrametricPotentials.SquareMixture.bottlenecks
#check UltrametricPotentials.SquareMixture.barycentric
#check UltrametricPotentials.SquareMixture.supports
#check UltrametricPotentials.SquareMixture.box
#check UltrametricPotentials.SquareMixture.probability
#check UltrametricPotentials.SquareMixture.total
#check UltrametricPotentials.SquareMixture.center
#check UltrametricPotentials.SquareMixture.pairs
#check UltrametricPotentials.SquareMixture.pair_bound
#check UltrametricPotentials.SquareMixture.scalar_bound
#check UltrametricPotentials.SquareMixture.half_variation
#check UltrametricPotentials.SquareMixture.cut_formula
#check UltrametricPotentials.SquareMixture.improved_bound
#check UltrametricPotentials.SquareMixture.traces
#check UltrametricPotentials.SquareMixture.better
#check UltrametricPotentials.SquareMixture.on_hull
#check UltrametricPotentials.SquareMixture.extension
#check UltrametricPotentials.SquareMixture.attained
#check UltrametricPotentials.SquareMixture.exact_square
#check UltrametricPotentials.Network.field_network_bound
#check UltrametricPotentials.Network.square_mst
#check UltrametricPotentials.Network.square_bound

#print axioms UltrametricPotentials.Network.Record.tight
#print axioms UltrametricPotentials.Network.mst_record_eligible
#print axioms UltrametricPotentials.Network.minimum_spanning_edge
#print axioms UltrametricPotentials.Network.mst_edge_eligible
#print axioms UltrametricPotentials.Network.Record.realize
#print axioms UltrametricPotentials.Network.extend_record
#print axioms UltrametricPotentials.Network.eligible_record
#print axioms UltrametricPotentials.Network.eligible_in_mst
#print axioms UltrametricPotentials.Network.eligible_iff_mst
#print axioms UltrametricPotentials.Network.eligible_union
#print axioms UltrametricPotentials.Network.spans_size
#print axioms UltrametricPotentials.Network.IsMST.no_loop
#print axioms UltrametricPotentials.Network.every_mst_edge
#print axioms UltrametricPotentials.Network.eligible_iff_some_mst
#print axioms UltrametricPotentials.Network.triangle_msts
#print axioms UltrametricPotentials.Network.tied_eligible_can_be_absent
#print axioms UltrametricPotentials.Moments.FanSix.r2
#print axioms UltrametricPotentials.Moments.FanSix.rp
#print axioms UltrametricPotentials.Moments.FanSix.face_data
#print axioms UltrametricPotentials.Moments.FanSix.positive
#print axioms UltrametricPotentials.Moments.FanSix.six_faces
#print axioms UltrametricPotentials.Moments.FanSix.distinct_ends
#print axioms UltrametricPotentials.Moments.FanSix.in_face_node
#print axioms UltrametricPotentials.Moments.FanSix.on_face
#print axioms UltrametricPotentials.Moments.FanSix.face_sq
#print axioms UltrametricPotentials.Moments.FanSix.radial_unit
#print axioms UltrametricPotentials.Moments.FanSix.rim_unit
#print axioms UltrametricPotentials.Moments.FanSix.coeff_ok
#print axioms UltrametricPotentials.Moments.FanSix.dual_bound
#print axioms UltrametricPotentials.Moments.FanSix.test_apply
#print axioms UltrametricPotentials.Moments.FanSix.test_step
#print axioms UltrametricPotentials.Moments.FanSix.walk_bound
#print axioms UltrametricPotentials.Moments.FanSix.lower
#print axioms UltrametricPotentials.Moments.FanSix.chord_le
#print axioms UltrametricPotentials.Moments.FanSix.far
#print axioms UltrametricPotentials.Moments.FanSix.positive_target
#print axioms UltrametricPotentials.Moments.FanSix.single
#print axioms UltrametricPotentials.Moments.FanSix.target_dist
#print axioms UltrametricPotentials.Moments.FanSix.target_region
#print axioms UltrametricPotentials.Moments.FanSix.dev_image
#print axioms UltrametricPotentials.Moments.FanSix.normSq
#print axioms UltrametricPotentials.Moments.FanSix.targets
#print axioms UltrametricPotentials.Moments.FanSix.centroid
#print axioms UltrametricPotentials.Moments.FanSix.no_center
#print axioms UltrametricPotentials.Moments.FanSix.pair_bounds
#print axioms UltrametricPotentials.Moments.FanSix.increasing
#print axioms UltrametricPotentials.Moments.FanSix.short
#print axioms UltrametricPotentials.Moments.FanSix.in_A
#print axioms UltrametricPotentials.Moments.FanSix.rim_mem
#print axioms UltrametricPotentials.Moments.FanSix.idx_spec
#print axioms UltrametricPotentials.Moments.FanSix.data_at
#print axioms UltrametricPotentials.Moments.FanSix.data_short
#print axioms UltrametricPotentials.Moments.FanSix.no_extension
#print axioms UltrametricPotentials.Moments.FanSix.one_corner_obstruction
#print axioms UltrametricPotentials.Operator.apply_T
#print axioms UltrametricPotentials.Operator.at_site
#print axioms UltrametricPotentials.Operator.on_segment
#print axioms UltrametricPotentials.Operator.constants
#print axioms UltrametricPotentials.Operator.convex_constraints
#print axioms UltrametricPotentials.Operator.positive
#print axioms UltrametricPotentials.Operator.monotone_data
#print axioms UltrametricPotentials.Operator.on_signed
#print axioms UltrametricPotentials.Operator.combination
#print axioms UltrametricPotentials.Operator.abs_hull_bound
#print axioms UltrametricPotentials.Operator.preserves_inequality
#print axioms UltrametricPotentials.Operator.good_convex
#print axioms UltrametricPotentials.Operator.convex_hull_bound
#print axioms UltrametricPotentials.ScalarInfimum.triangle
#print axioms UltrametricPotentials.ScalarInfimum.self
#print axioms UltrametricPotentials.ScalarInfimum.exists_cost
#print axioms UltrametricPotentials.ScalarInfimum.lower
#print axioms UltrametricPotentials.ScalarInfimum.agrees
#print axioms UltrametricPotentials.ScalarInfimum.one_side
#print axioms UltrametricPotentials.ScalarInfimum.global_bound
#print axioms UltrametricPotentials.Separate.signed_value
#print axioms UltrametricPotentials.Separate.unit_table
#print axioms UltrametricPotentials.Separate.bottle
#print axioms UltrametricPotentials.Separate.side
#print axioms UltrametricPotentials.Separate.formula
#print axioms UltrametricPotentials.Separate.sum_potentials
#print axioms UltrametricPotentials.Separate.far
#print axioms UltrametricPotentials.Separate.outside
#print axioms UltrametricPotentials.Separate.on_boundary
#print axioms UltrametricPotentials.Separate.enlarged
#print axioms UltrametricPotentials.Separate.separate_extensions
#print axioms UltrametricPotentials.Network.penalizedCost_dom
#print axioms UltrametricPotentials.Network.short_path_of_tight
#print axioms UltrametricPotentials.Network.mst_components
#print axioms UltrametricPotentials.Network.mst_iff_no_shorter_chain
#print axioms UltrametricPotentials.Network.theorem11_mst
#print axioms UltrametricPotentials.Network.sharp_mst_approximation
#print axioms UltrametricPotentials.Moments.Flip.every_minimum_contains
#print axioms UltrametricPotentials.SquareMixture.product_isometry
#print axioms UltrametricPotentials.SquareMixture.diagonals
#print axioms UltrametricPotentials.SquareMixture.sides_unit
#print axioms UltrametricPotentials.SquareMixture.bottlenecks
#print axioms UltrametricPotentials.SquareMixture.barycentric
#print axioms UltrametricPotentials.SquareMixture.supports
#print axioms UltrametricPotentials.SquareMixture.box
#print axioms UltrametricPotentials.SquareMixture.probability
#print axioms UltrametricPotentials.SquareMixture.total
#print axioms UltrametricPotentials.SquareMixture.center
#print axioms UltrametricPotentials.SquareMixture.pairs
#print axioms UltrametricPotentials.SquareMixture.pair_bound
#print axioms UltrametricPotentials.SquareMixture.scalar_bound
#print axioms UltrametricPotentials.SquareMixture.half_variation
#print axioms UltrametricPotentials.SquareMixture.cut_formula
#print axioms UltrametricPotentials.SquareMixture.improved_bound
#print axioms UltrametricPotentials.SquareMixture.traces
#print axioms UltrametricPotentials.SquareMixture.better
#print axioms UltrametricPotentials.SquareMixture.on_hull
#print axioms UltrametricPotentials.SquareMixture.extension
#print axioms UltrametricPotentials.SquareMixture.attained
#print axioms UltrametricPotentials.SquareMixture.exact_square
#print axioms UltrametricPotentials.Network.field_network_bound
#print axioms UltrametricPotentials.Network.square_mst
#print axioms UltrametricPotentials.Network.square_bound
