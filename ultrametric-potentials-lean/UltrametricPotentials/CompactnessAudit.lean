import FlatLimit
open UltrametricPotentials UltrametricPotentials.Moments

-- Admissible configurations and boundary caps
#print Present.Splits
#print Present.Pattern
#print Present.Oriented
#print Present.Normal
#print Present.normalize
#print Perturb.Within
#print Collapse.cornerDist
#print Present.Admissible
#print Present.slice
#print Present.family
#print Present.radius
#check Present.finite_triangulations
#check Present.travel_normalize
#check Present.side_distance
#check Present.rooted_bound
#check Present.fixed_compact
#check Present.section_5_1_compact
#check Present.family_nonempty_iff
#check Present.subsequence_uniform
#check Present.squares_compact

-- Extremal selection and fan comparison
#print Present.table
#print Perturb.objective
#print Present.Preferred
#print Present.Global
#print Present.Winner
#print Perturb.Selected
#check Present.two_minima
#check Present.exists_selected
#check Present.exists_for_input
#check Present.Winner.transfer
#check Present.Winner.selected

-- The geometric input and the two metric models
#print Indexed
#print Vary.Triangle
#print Present.Matches
#print Vary.LocalMinimum
#check Present.Coded.injective
#check Present.Coded.cells_eq
#check Present.Matches.metric
#check Present.Matches.original
#check Present.exists_from_indexed
#check Present.Winner.comparisons
#check Present.Winner.active
#check Present.Winner.visible

-- Strictly positive triangles alone
#print Present.FlatLimit.u
#print Present.FlatLimit.lower
#print Present.FlatLimit.caps
#print Present.FlatLimit.positive
#check Present.FlatLimit.ultra
#check Present.FlatLimit.flat
#check Present.FlatLimit.not_compact

-- PolygonPatterns.lean
#print axioms Moments.Present.Splits.face
#print axioms Moments.Present.Splits.indices
#print axioms Moments.Present.Splits.base
#print axioms Moments.Present.Splits.chain
#print axioms Moments.Present.Pattern.boundary
#print axioms Moments.Present.Pattern.face_bound
#print axioms Moments.Present.Pattern.in_catalog
#print axioms Moments.Present.Pattern.ext_faces
#print axioms Moments.Present.finite_triangulations

-- RootNormalization.lean
#print axioms Moments.Present.StrictFaces.weak
#print axioms Moments.Present.normal_normalize
#print axioms Moments.Present.normalize_eq
#print axioms Moments.Present.area_normalize
#print axioms Moments.Present.oriented_normalize
#print axioms Moments.Present.position_normalize
#print axioms Moments.Present.path_congr
#print axioms Moments.Present.travel_normalize
#print axioms Moments.Present.corner_normalize
#print axioms Moments.Present.Admissible.normalized

-- BoundaryBounds.lean
#print axioms Moments.Present.side_in_face
#print axioms Moments.Present.side_distance
#print axioms Moments.Present.edge_bound
#print axioms Moments.Present.chain_bound
#print axioms Moments.Present.radius_nonneg
#print axioms Moments.Present.rooted_bound
#print axioms Moments.Present.prod_le_length
#print axioms Moments.Present.all_bounded

-- CompactPresentations.lean
#print axioms Moments.Present.area_continuous
#print axioms Moments.Present.orientations_closed
#print axioms Moments.Present.normal_closed
#print axioms Moments.Present.admissible_closed
#print axioms Moments.Present.fixed_compact
#print axioms Moments.Present.family_eq
#print axioms Moments.Present.section_5_1_compact
#print axioms Moments.Present.family_nonempty_iff
#print axioms Moments.Present.entry_continuous
#print axioms Moments.Present.energy_continuous
#print axioms Moments.Present.secondary_continuous

-- SelectedMinimum.lean
#print axioms Moments.Present.two_minima
#print axioms Moments.Present.global_of_normalized
#print axioms Moments.Present.exists_selected
#print axioms Moments.Present.exists_from_competitor
#print axioms Moments.Present.exists_for_input
#print axioms Moments.Present.Winner.normal
#print axioms Moments.Present.Winner.feasible
#print axioms Moments.Present.Winner.bounds
#print axioms Moments.Present.Winner.compare
#print axioms Moments.Present.Winner.same_pattern

-- FanSelection.lean
#print axioms Moments.Present.fan_split
#print axioms Moments.Present.fan_strict
#print axioms Moments.Present.fan_table
#print axioms Moments.Present.fan_admissible
#print axioms Moments.Present.Global.fan
#print axioms Moments.Present.Winner.selected
#print axioms Moments.Present.exists_with_fan_comparison

-- CompactLimits.lean
#print axioms Moments.Present.fixed_subsequence
#print axioms Moments.Present.subsequence_uniform
#print axioms Moments.Present.squares_continuous
#print axioms Moments.Present.squares_compact

-- CornerCharts.lean
#print axioms Moments.Present.Matches.triangular
#print axioms Moments.Present.Matches.code
#print axioms Moments.Present.Coded.mark
#print axioms Moments.Present.Coded.placed
#print axioms Moments.Present.identical
#print axioms Moments.Present.simplex_node
#print axioms Moments.Present.node_simplex
#print axioms Moments.Present.chart_image

-- SharedFaces.lean
#print axioms Moments.Present.inter_cell
#print axioms Moments.Present.cell_mix
#print axioms Moments.Present.cell_injective
#print axioms Moments.Present.shared_position
#print axioms Moments.Present.Coded.image
#print axioms Moments.Present.Coded.injective
#print axioms Moments.Present.Coded.cells_eq

-- PresentationMetric.lean
#print axioms Moments.Present.image_walk
#print axioms Moments.Present.Matches.metric
#print axioms Moments.Present.Matches.original
#print axioms Moments.Present.Matches.strict
#print axioms Moments.Present.objective_congr
#print axioms Moments.Present.reverse_table

-- RealizedSelection.lean
#print axioms Moments.Present.Global.transfer
#print axioms Moments.Present.Winner.transfer
#print axioms Moments.Present.exists_from_indexed
#print axioms Moments.Present.Global.local_minimum
#print axioms Moments.Present.Winner.comparisons
#print axioms Moments.Present.Winner.active
#print axioms Moments.Present.Winner.visible

-- FlatLimit.lean
#print axioms Moments.Present.FlatLimit.ultra
#print axioms Moments.Present.FlatLimit.one_face
#print axioms Moments.Present.FlatLimit.triple
#print axioms Moments.Present.FlatLimit.height
#print axioms Moments.Present.FlatLimit.squared
#print axioms Moments.Present.FlatLimit.feasible
#print axioms Moments.Present.FlatLimit.strict
#print axioms Moments.Present.FlatLimit.flat
#print axioms Moments.Present.FlatLimit.not_compact
