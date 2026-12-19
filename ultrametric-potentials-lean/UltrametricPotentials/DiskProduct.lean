import WeightedCAT
import QuotientCAT
import AverageMaps
/-!
# The product of the actual quotient spaces from Task C

All bounds and comparisons are for the very same family of disks,
positive weights, and chosen coordinate maps.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset Filter Topology
open scoped Classical

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {X : Model n}
  {z : Presentation n}

namespace DiskAverage
variable (A : DiskAverage X D lab)

abbrev Factor (k : Fin A.count) := (A.disk k).1.boundary.Space (A.disk k).2

abbrev Product := WeightedProduct A.Factor A.weight A.positive

def cornerTuple (i : ℕ) : A.Product := ⟨A.tupleCorner i⟩

instance inhabitedProduct : Nonempty A.Product := ⟨A.cornerTuple 0⟩

theorem factor_compact (k : Fin A.count) : CompactSpace (A.Factor k) :=
  ⟨QuotientDisk.compact (A.disk k).1 (A.disk k).2⟩

instance productCompact : CompactSpace A.Product := by
  letI : ∀ k, CompactSpace (A.Factor k) := A.factor_compact
  exact WeightedProduct.compact

def factorCAT (k : Fin A.count) : CAT (A.Factor k) :=
  QuotientDisk.cat (A.disk k).1 (A.disk k).2

def productCAT : CAT A.Product := WeightedProduct.cat A.factorCAT

theorem product_dist (x y : A.Product) : dist x y = A.weightedDist x.val y.val := rfl

theorem product_sq (x y : A.Product) :
    dist x y ^ 2 = ∑ k, A.weight k * dist (x.val k) (y.val k) ^ 2 :=
  WeightedProduct.dist_sq x y

theorem product_mean (x y : A.Product) :
    ∑ k, A.weight k * dist (x.val k) (y.val k) ≤ dist x y :=
  WeightedProduct.mean_bound x y A.total

theorem product_segment (x y : A.Product) (t : ℝ) (k : Fin A.count) :
    (A.productCAT.seg x y t).val k = (A.factorCAT k).seg (x.val k) (y.val k) t := rfl

theorem tuple_short (hi : i ≤ n) (hj : j ≤ n) :
    dist (A.cornerTuple i) (A.cornerTuple j) ≤ dist (X.mark i) (X.mark j) :=
  A.corners_short hi hj

theorem tuple_tight (h : (i,j) ∈ inputSides X D lab) :
    dist (A.cornerTuple i) (A.cornerTuple j) = dist (X.mark i) (X.mark j) :=
  A.corners_tight h

/-- The whole product statement, with no induction hypothesis required
once the family has been supplied. -/
theorem product_geometry :
    CompactSpace A.Product ∧ Nonempty A.Product ∧
    (∀ x y : A.Product, dist x y ^ 2 = ∑ k, A.weight k * dist (x.val k) (y.val k) ^ 2) ∧
    (∃ G : CAT A.Product, ∀ x y t k,
      (G.seg x y t).val k = (A.factorCAT k).seg (x.val k) (y.val k) t) ∧
    (∀ i ≤ n, ∀ j ≤ n, dist (A.cornerTuple i) (A.cornerTuple j) ≤ dist (X.mark i) (X.mark j)) ∧
    (∀ i j, (i,j) ∈ inputSides X D lab →
      dist (A.cornerTuple i) (A.cornerTuple j) = dist (X.mark i) (X.mark j)) :=
  ⟨A.productCompact,A.inhabitedProduct,A.product_sq,⟨A.productCAT,A.product_segment⟩,
    fun _ hi _ hj => A.tuple_short hi hj,fun _ _ h => A.tuple_tight h⟩

/-- Use the bounded occurrence index of each marked point to supply the
finite data required by the intrinsic extension theorem. -/
theorem extend :
    ∃ G : X.Space → A.Product, (∀ i ≤ n, G (X.mark i) = A.cornerTuple i) ∧
      ∀ x y, dist (G x) (G y) ≤ dist x y := by
  have index_of (u : ↥X.marks) : ∃ i ≤ n, X.mark i = u.val :=
    X.mem_marks.mp u.property
  choose idx bound eq using index_of
  let g := fun u : ↥X.marks => A.cornerTuple (idx u)
  have short (u v : ↥X.marks) : dist (g u) (g v) ≤ dist u.val v.val := by
    have e := A.tuple_short (bound u) (bound v)
    rwa [eq u,eq v] at e
  obtain ⟨G,hG,lip⟩ := X.extension A.productCAT (Finset.Subset.refl _) g short
  refine ⟨G,?_,lip⟩
  intro i hi
  let u : ↥X.marks := ⟨X.mark i,X.mark_mem hi⟩
  exact (hG u).trans (congrArg A.cornerTuple (X.distinct (bound u) hi (eq u)))

end DiskAverage

end UltrametricPotentials.Moments.Flip
