import OverlapCheck
open UltrametricPotentials UltrametricPotentials.Moments

-- Exact inputs and the two existing predicates
#print Present.Splits
#print Present.Pattern
#print Present.StrictFaces
#print Indexed
#print Present.Matches
#print Intrinsic.Polygon
#print Intrinsic.Opposite
#print Realize.Model
#check Realize.positive_realization
#check Realize.material_bijection
#check Realize.Model.materialHomeomorph
#check Realize.Model.homeomorph_project
#check Realize.Model.face_count
#check Realize.Model.triangle_exact
#check Realize.Model.indexed
#check Realize.Model.matching
#check Realize.Model.metric_table
#check Realize.Model.affine_table
#check Realize.Model.charts
#check Realize.Model.cat
#check Realize.Model.extension

-- Separation, compactness, incidence, gluing, and local geometry
#check Realize.coordinate_short
#check Realize.positive_separation
#check Realize.Model.tile_inter
#check Realize.Model.tile_dist
#check Realize.Model.compact_tile
#check Realize.Model.compact
#check Realize.third_sides
#check Realize.Model.cut_cover
#check Realize.Model.cut_inter
#check Realize.Model.face_tree
#check Realize.Model.dist_raw
#check Realize.Model.intrinsic
#check Realize.Model.shared_indices
#check Realize.Model.edge_image_exact
#check Realize.Model.common
#check Realize.Model.sides
#check Realize.Model.polygon

-- Application to a positive selected minimum
#print Present.Winner
#print Present.Global
#print Perturb.Active
#print Realize.VisibleOn
#check Realize.positive_comparisons
#check Realize.positive_active
#check Realize.positive_visible
#check Realize.selected_alternative

-- Overlapping development
#print Realize.Overlap.points
#check Realize.Overlap.positive
#check Realize.Overlap.same_image
#check Realize.Overlap.coincident_marks
#check Realize.Overlap.overlapping_interiors

-- PositiveSeparation.lean
#print axioms Moments.Realize.constant_slope
#print axioms Moments.Realize.fst_slope
#print axioms Moments.Realize.snd_slope
#print axioms Moments.Realize.Slope.add
#print axioms Moments.Realize.Slope.scale
#print axioms Moments.Realize.Slope.sub
#print axioms Moments.Realize.chart_slope
#print axioms Moments.Realize.chart_inverse
#print axioms Moments.Realize.coordinate_short
#print axioms Moments.Realize.positive_separation
#print axioms Moments.Realize.projection_injective

-- MaterialDisk.lean
#print axioms Moments.Realize.Model.raw_mem
#print axioms Moments.Realize.Model.put_raw
#print axioms Moments.Realize.Model.raw_put
#print axioms Moments.Realize.Model.raw_injective
#print axioms Moments.Realize.Model.raw_mark
#print axioms Moments.Realize.Model.dev_mark
#print axioms Moments.Realize.Model.distinct
#print axioms Moments.Realize.Model.mem_marks
#print axioms Moments.Realize.Model.mark_mem
#print axioms Moments.Realize.Model.mark_tile
#print axioms Moments.Realize.Model.mem_faces
#print axioms Moments.Realize.Model.tile_mem
#print axioms Moments.Realize.Model.tile_mono
#print axioms Moments.Realize.Model.tile_inter
#print axioms Moments.Realize.Model.region_mem
#print axioms Moments.Realize.Model.region_full
#print axioms Moments.Realize.Model.dist_mark
#print axioms Moments.Realize.Model.tile_dist
#print axioms Moments.Realize.Model.put_dist
#print axioms Moments.Realize.Model.put_tile
#print axioms Moments.Realize.Model.dev_put

-- CompactTiles.lean
#print axioms Moments.Realize.simplex_compact
#print axioms Moments.Realize.coordinate_distance
#print axioms Moments.Realize.simplex_mix
#print axioms Moments.Realize.Model.continuous_put
#print axioms Moments.Realize.Model.compact_tile
#print axioms Moments.Realize.Model.tile_cell
#print axioms Moments.Realize.Model.closed
#print axioms Moments.Realize.Model.cell
#print axioms Moments.Realize.Model.compact

-- PolygonIncidence.lean
#print axioms Moments.Realize.no_cross
#print axioms Moments.Realize.confines
#print axioms Moments.Realize.base_face
#print axioms Moments.Realize.link_face
#print axioms Moments.Realize.face_card
#print axioms Moments.Realize.third_corner
#print axioms Moments.Realize.third_sides

-- IndexedSeams.lean
#print axioms Moments.Realize.Model.outside_mem
#print axioms Moments.Realize.Model.cut_cover
#print axioms Moments.Realize.Model.cut_inter
#print axioms Moments.Realize.Model.join_cut
#print axioms Moments.Realize.Model.region_sub
#print axioms Moments.Realize.Model.attach
#print axioms Moments.Realize.Model.region_fork
#print axioms Moments.Realize.Model.region_tree
#print axioms Moments.Realize.Model.face_tree

-- RealizedLengths.lean
#print axioms Moments.Realize.Model.broken
#print axioms Moments.Realize.Model.dist_raw
#print axioms Moments.Realize.Model.intrinsic
#print axioms Moments.Realize.Model.face_chart
#print axioms Moments.Realize.Model.matching
#print axioms Moments.Realize.Model.link_bound
#print axioms Moments.Realize.Model.edge
#print axioms Moments.Realize.Model.order

-- CornerIntersections.lean
#print axioms Moments.Realize.single_support
#print axioms Moments.Realize.pair_subset
#print axioms Moments.Realize.order_area
#print axioms Moments.Realize.area_ne
#print axioms Moments.Realize.Model.extreme
#print axioms Moments.Realize.Model.supported_pair
#print axioms Moments.Realize.Model.shared_indices

-- SharedInterval.lean
#print axioms Moments.Realize.normal_line
#print axioms Moments.Realize.open_segment
#print axioms Moments.Realize.Model.inner_edge
#print axioms Moments.Realize.Model.edge_image_exact
#print axioms Moments.Realize.Model.edge_ne
#print axioms Moments.Realize.Model.common

-- OrientedSeams.lean
#print axioms Moments.Realize.face_height
#print axioms Moments.Realize.reverse_opposite
#print axioms Moments.Realize.Model.oriented_pair
#print axioms Moments.Realize.Model.sides
#print axioms Moments.Realize.Model.polygon
#print axioms Moments.Realize.Model.indexed

-- PositiveRealization.lean
#print axioms Moments.Realize.Model.charts
#print axioms Moments.Realize.Model.metric_table
#print axioms Moments.Realize.Model.affine_table
#print axioms Moments.Realize.Model.extension
#print axioms Moments.Realize.positive_realization
#print axioms Moments.Realize.material_bijection

-- PositiveMinimum.lean
#print axioms Moments.Realize.positive_comparisons
#print axioms Moments.Realize.positive_active
#print axioms Moments.Realize.positive_visible
#print axioms Moments.Realize.selected_alternative

-- MaterialTopology.lean
#print axioms Moments.Realize.Model.coordinate_bound
#print axioms Moments.Realize.Model.raw_continuous
#print axioms Moments.Realize.Model.homeomorph_project
#print axioms Moments.Realize.Model.project_continuous
#print axioms Moments.Realize.Model.face_injective
#print axioms Moments.Realize.Model.face_count
#print axioms Moments.Realize.Model.triangle_exact

-- OverlapCheck.lean
#print axioms Moments.Realize.Overlap.positive
#print axioms Moments.Realize.Overlap.interior_in
#print axioms Moments.Realize.Overlap.developed
#print axioms Moments.Realize.Overlap.overlapping_interiors
#print axioms Moments.Realize.Overlap.coincident_marks
#print axioms Moments.Realize.Overlap.fan_image
#print axioms Moments.Realize.Overlap.same_image
