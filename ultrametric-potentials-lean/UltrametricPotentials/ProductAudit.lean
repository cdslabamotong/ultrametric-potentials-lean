import ProductChecks
open UltrametricPotentials UltrametricPotentials.Moments

-- Quotient geometry for arbitrary presentations
#check Realize.QuotientDisk.compact
#check Realize.QuotientDisk.crossing
#check Realize.QuotientDisk.seam
#check Realize.QuotientDisk.comparison
#print Realize.QuotientDisk.cat

-- Weighted product
#print Intrinsic.CAT
#print Intrinsic.WeightedProduct
#print Intrinsic.WeightedProduct.d
#check Intrinsic.WeightedProduct.dist_sq
#check Intrinsic.WeightedProduct.projection_bound
#check Intrinsic.WeightedProduct.mean_bound
#check Intrinsic.WeightedProduct.compact
#check Intrinsic.WeightedProduct.speed
#check Intrinsic.WeightedProduct.comparison
#print Intrinsic.WeightedProduct.cat
#check Intrinsic.WeightedProduct.at_apply

-- Application to the single family selected by Task C
#check Flip.task_C_with_maps
#print Flip.DiskAverage.Product
#check Flip.DiskAverage.product_geometry
#check Flip.DiskAverage.extend
#print Flip.DiskAverage.Extension
#check Flip.DiskAverage.preserve_side
#print Flip.task_D

-- Pullback and induction
#print Flip.DiskAverage.blendMap
#check Flip.DiskAverage.blend_bound
#check Flip.DiskAverage.pullback
#check Flip.product_step
#print Flip.SmallerCoordinates
#print Flip.positive_disk_coordinates
#print Flip.disk_solution
#print Flip.tightRim
#print Flip.QuotientWeights
#print Flip.disk_coordinates

-- Tests
#check Flip.ProductCheck.collapsed_product
#check Flip.ProductCheck.unequal
#check Flip.ProductCheck.strict_mean
#check Flip.ProductCheck.expanding_projection
#check Flip.ProductCheck.identification
#check Flip.ProductCheck.folded_closing
#check Flip.ProductCheck.equilateral_extension

-- QuotientTiles.lean
#print axioms Moments.Realize.QuotientDisk.tile
#print axioms Moments.Realize.QuotientDisk.face_dist
#print axioms Moments.Realize.QuotientDisk.compact_tile
#print axioms Moments.Realize.QuotientDisk.tile_piece
#print axioms Moments.Realize.QuotientDisk.full
#print axioms Moments.Realize.QuotientDisk.compact

-- QuotientSeams.lean
#print axioms Moments.Realize.QuotientDisk.exterior
#print axioms Moments.Realize.QuotientDisk.exterior_mem
#print axioms Moments.Realize.QuotientDisk.shared
#print axioms Moments.Realize.QuotientDisk.cover
#print axioms Moments.Realize.QuotientDisk.walk_cross
#print axioms Moments.Realize.QuotientDisk.crossing
#print axioms Moments.Realize.QuotientDisk.seam

-- QuotientCAT.lean
#print axioms Moments.Realize.QuotientDisk.domain_sub
#print axioms Moments.Realize.QuotientDisk.region_sub
#print axioms Moments.Realize.QuotientDisk.attach
#print axioms Moments.Realize.QuotientDisk.fork
#print axioms Moments.Realize.QuotientDisk.subtree
#print axioms Moments.Realize.QuotientDisk.comparison
#print axioms Moments.Realize.QuotientDisk.cat

-- WeightedMetric.lean
#print axioms Intrinsic.WeightedProduct
#print axioms Intrinsic.WeightedProduct.cauchy
#print axioms Intrinsic.WeightedProduct.d
#print axioms Intrinsic.WeightedProduct.d_sq
#print axioms Intrinsic.WeightedProduct.term
#print axioms Intrinsic.WeightedProduct.separates
#print axioms Intrinsic.WeightedProduct.triangle
#print axioms Intrinsic.WeightedProduct.metric
#print axioms Intrinsic.WeightedProduct.dist_sq
#print axioms Intrinsic.WeightedProduct.projection_bound
#print axioms Intrinsic.WeightedProduct.mean_bound

-- WeightedCAT.lean
#print axioms Intrinsic.WeightedProduct.continuous_pack
#print axioms Intrinsic.WeightedProduct.continuous_eval
#print axioms Intrinsic.WeightedProduct.compact
#print axioms Intrinsic.WeightedProduct.segment
#print axioms Intrinsic.WeightedProduct.speed
#print axioms Intrinsic.WeightedProduct.comparison
#print axioms Intrinsic.WeightedProduct.cat
#print axioms Intrinsic.WeightedProduct.seg_apply
#print axioms Intrinsic.WeightedProduct.at_apply

-- DiskProduct.lean
#print axioms Moments.Flip.DiskAverage.Factor
#print axioms Moments.Flip.DiskAverage.Product
#print axioms Moments.Flip.DiskAverage.cornerTuple
#print axioms Moments.Flip.DiskAverage.inhabitedProduct
#print axioms Moments.Flip.DiskAverage.factor_compact
#print axioms Moments.Flip.DiskAverage.productCompact
#print axioms Moments.Flip.DiskAverage.factorCAT
#print axioms Moments.Flip.DiskAverage.productCAT
#print axioms Moments.Flip.DiskAverage.product_dist
#print axioms Moments.Flip.DiskAverage.product_sq
#print axioms Moments.Flip.DiskAverage.product_mean
#print axioms Moments.Flip.DiskAverage.product_segment
#print axioms Moments.Flip.DiskAverage.tuple_short
#print axioms Moments.Flip.DiskAverage.tuple_tight
#print axioms Moments.Flip.DiskAverage.product_geometry
#print axioms Moments.Flip.DiskAverage.extend

-- ProductSides.lean
#print axioms Moments.Flip.projected_rim_at
#print axioms Moments.Flip.short_at
#print axioms Moments.Flip.DiskAverage.factor_rim
#print axioms Moments.Flip.DiskAverage.preserve_side
#print axioms Moments.Flip.DiskAverage.Extension
#print axioms Moments.Flip.DiskAverage.extension_exists
#print axioms Moments.Flip.DiskAverage.extension_mean
#print axioms Moments.Flip.DiskAverage.extension_trace
#print axioms Moments.Flip.task_D

-- ProductPullback.lean
#print axioms Moments.Flip.DiskAverage.blendMap
#print axioms Moments.Flip.DiskAverage.blend_nonneg
#print axioms Moments.Flip.DiskAverage.blend_total
#print axioms Moments.Flip.DiskAverage.blend_agrees
#print axioms Moments.Flip.DiskAverage.blend_corner
#print axioms Moments.Flip.DiskAverage.blend_cut
#print axioms Moments.Flip.DiskAverage.blend_cuts
#print axioms Moments.Flip.DiskAverage.blend_bound
#print axioms Moments.Flip.DiskAverage.pullback
#print axioms Moments.Flip.product_step

-- DiskInduction.lean
#print axioms Moments.Flip.positive_disk_coordinates
#print axioms Moments.Flip.all_smaller
#print axioms Moments.Flip.disk_solution
#print axioms Moments.Flip.tightRim
#print axioms Moments.Flip.disk_coordinates

-- ProductChecks.lean
#print axioms Moments.Flip.ProductCheck.w
#print axioms Moments.Flip.ProductCheck.positive
#print axioms Moments.Flip.ProductCheck.normalized
#print axioms Moments.Flip.ProductCheck.flat
#print axioms Moments.Flip.ProductCheck.Pair
#print axioms Moments.Flip.ProductCheck.v
#print axioms Moments.Flip.ProductCheck.collapsed_product
#print axioms Moments.Flip.ProductCheck.factor_length
#print axioms Moments.Flip.ProductCheck.unequal
#print axioms Moments.Flip.ProductCheck.strict_mean
#print axioms Moments.Flip.ProductCheck.expanding_projection
#print axioms Moments.Flip.ProductCheck.identification
#print axioms Moments.Flip.ProductCheck.folded_closing
#print axioms Moments.Flip.ProductCheck.equilateral_extension
