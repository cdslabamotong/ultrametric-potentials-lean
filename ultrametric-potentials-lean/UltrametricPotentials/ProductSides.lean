import DiskProduct
/-!
# Parameter preservation on the original tight sides

Endpoint equality in the weighted metric forces the extension to follow
the product segment. Each of its coordinates is the projection of the
abstract edge point at the original parameter.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset Filter Topology
open scoped Classical

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {X : Model n}
  {z : Presentation n}

variable {t : ℝ}

theorem projected_rim_at (T : Pattern n) (p : Config) (s : RimSide n i j)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    At (projection T.boundary p (corner i)) (projection T.boundary p (corner j)) t
      (projection T.boundary p (edgePoint i j t)) := by
  obtain ⟨hi,hj,ne,I,m,a,b⟩ := rim_incidence T s
  have e := enlarge (edge_point ne ht) (pair_subset a b)
  have x := segment_length (p i) (p j) ht.1
  have y := segment_length (p i) (p j) ht.2
  rw [corner_start,sub_zero] at x
  rw [corner_end] at y
  rw [At,projected_corner _ _ hi hj,rim_distance T p s,
    QuotientDisk.face_dist m (corner_mem.mpr a) e,QuotientDisk.face_dist m e (corner_mem.mpr b),
    position_corner _ hi,position_corner _ hj,on_edge hi hj]
  exact ⟨x,y⟩

theorem short_at {U V : Type*} [MetricSpace U] [MetricSpace V] {f : U → V}
    (lip : ∀ x y, dist (f x) (f y) ≤ dist x y) {a b z : U}
    (tight : dist (f a) (f b) = dist a b) (h : At a b t z) :
    At (f a) (f b) t (f z) := by
  have l := (lip a z).trans_eq h.1
  have r := (lip z b).trans_eq h.2
  have d := dist_triangle (f a) (f z) (f b)
  rw [tight] at d
  rw [At,tight]
  constructor <;> linarith only [l,r,d]

namespace DiskAverage
variable (A : DiskAverage X D lab)

theorem factor_rim (s : RimSide n i j) (ht : t ∈ Set.Icc (0:ℝ) 1) (k : Fin A.count) :
    (A.factorCAT k).seg ((A.cornerTuple i).val k) ((A.cornerTuple j).val k) t =
      projection (A.disk k).1.boundary (A.disk k).2 (edgePoint i j t) := by
  have h := projected_rim_at (A.disk k).1 (A.disk k).2 s ht
  exact (A.factorCAT k).on_segment ht h.1 h.2

/-- Every such extension works. There is no need to arrange special
choices by the intrinsic extension algorithm. -/
theorem preserve_side {G : X.Space → A.Product}
    (mark : ∀ i ≤ n, G (X.mark i) = A.cornerTuple i)
    (lip : ∀ x y, dist (G x) (G y) ≤ dist x y)
    (s : (i,j) ∈ inputSides X D lab) (ht : t ∈ Set.Icc (0:ℝ) 1) (k : Fin A.count) :
    (G (X.put (edgePoint i j t))).val k =
      projection (A.disk k).1.boundary (A.disk k).2 (edgePoint i j t) := by
  obtain ⟨hi,hj,_⟩ := rim_incidence X.pattern s.1
  have tight : dist (G (X.mark i)) (G (X.mark j)) = dist (X.mark i) (X.mark j) := by
    rw [mark i hi,mark j hj,A.tuple_tight s]
  have e : At (X.mark i) (X.mark j) t (X.put (edgePoint i j t)) :=
    projected_rim_at X.pattern X.p s.1 ht
  have r := short_at lip tight e
  rw [mark i hi,mark j hj] at r
  exact (WeightedProduct.at_apply A.factorCAT ht r.1 r.2 k).trans (A.factor_rim s.1 ht k)

/-- Data available for the pullback of the common probability vectors. -/
structure Extension (G : X.Space → A.Product) : Prop where
  mark : ∀ i ≤ n, G (X.mark i) = A.cornerTuple i
  short : ∀ x y, dist (G x) (G y) ≤ dist x y
  side : ∀ i j, (i,j) ∈ inputSides X D lab → ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ k,
    (G (X.put (edgePoint i j t))).val k =
      projection (A.disk k).1.boundary (A.disk k).2 (edgePoint i j t)

theorem extension_exists : ∃ G, A.Extension G := by
  obtain ⟨G,h,l⟩ := A.extend
  exact ⟨G,h,l,fun _ _ s _ ht => A.preserve_side h l s ht⟩

theorem extension_mean {G : X.Space → A.Product} (e : A.Extension G) (x y : X.Space) :
    ∑ k, A.weight k * dist ((G x).val k) ((G y).val k) ≤ dist x y :=
  (A.product_mean (G x) (G y)).trans (e.short x y)

theorem extension_trace {G : X.Space → A.Product} (e : A.Extension G)
    (s : (i,j) ∈ inputSides X D lab) (ht : t ∈ Set.Icc (0:ℝ) 1) (k : Fin A.count) :
    A.coordinates k ((G (X.put (edgePoint i j t))).val k) =
      lineWeights (lab (index n i)) (lab (index n j)) t := by
  rw [e.side i j s t ht k,A.trace s t ht k]

end DiskAverage

/-- Task C followed by the compact weighted CAT product and the
intrinsic extension, retaining the same family for every point and cut. -/
theorem task_D
    (lower : ∀ x y, costs D lab x y ≤ cornerDist X.pattern.faces n X.p x.val y.val)
    (ih : SmallerCoordinates n D) :
    ∃ A : DiskAverage X D lab, CompactSpace A.Product ∧ Nonempty A.Product ∧
      (∃ C : CAT A.Product, ∀ x y t k,
        (C.seg x y t).val k = (A.factorCAT k).seg (x.val k) (y.val k) t) ∧
      (∀ x y : A.Product, dist x y ^ 2 = ∑ k, A.weight k * dist (x.val k) (y.val k) ^ 2) ∧
      ∃ G : X.Space → A.Product, A.Extension G := by
  obtain ⟨A⟩ := task_C_with_maps lower ih
  exact ⟨A,A.productCompact,A.inhabitedProduct,⟨A.productCAT,A.product_segment⟩,
    A.product_sq,A.extension_exists⟩

end UltrametricPotentials.Moments.Flip
