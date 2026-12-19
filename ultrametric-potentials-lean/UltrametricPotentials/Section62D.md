# Draft 7, Section 6.2 · The weighted CAT(0) product

**Task D is verified in Lean 4.19.0.** The proof applies to the actual
quotient disks selected in [Task C](Section61C.md), including factors
with zero-area faces. The pullback also checks, so strong induction
now gives [`disk_coordinates`](DiskInduction.lean) for every admissible
numbered presentation with weakly oriented faces.

## Which statement to use

| Result | What it supplies |
|---|---|
| [`WeightedProduct.cat`](WeightedCAT.lean) | CAT(0) comparison and a common segment parameter for any finite family of CAT(0) metric spaces with positive real weights |
| [`QuotientDisk.cat`](QuotientCAT.lean) | The comparison on each quotient, with no area or orientation assumption |
| [`DiskAverage.product_geometry`](DiskProduct.lean) | Compactness, nonemptiness, the metric formula, CAT(0), and the corner inequalities for a supplied family |
| [`task_D`](ProductSides.lean) | A family and a single nonexpanding extension on the source disk, conditional on the smaller positive cases used in Task C |
| [`DiskAverage.pullback`](ProductPullback.lean) | The required probability coordinates obtained by averaging over that family |
| [`positive_disk_coordinates` and `disk_coordinates`](DiskInduction.lean) | The positive and weakly oriented disk results with the induction hypothesis discharged |

Inside `UltrametricPotentials` the first two namespaces are
`Intrinsic.WeightedProduct` and `Moments.Realize.QuotientDisk`.
The disk application is in `Moments.Flip`.

## The geometric point at a collapse

A face can shrink to a segment or a point. Different abstract points
can then represent the same quotient point. A proof that uses the
inverse of the quotient projection on positive disks would require a
new justification here.

On a single face the quotient distance equals the Euclidean distance
between the developed points. [QuotientTiles](QuotientTiles.lean)
uses the affine combination of any two representatives. The Euclidean
chord identity gives the quadratic comparison directly. Projected
faces are compact by continuity, and finitely many cover the disk.

[QuotientSeams](QuotientSeams.lean) tests arbitrary face walks in the
**whole** disk. For representatives on opposite sides of a diagonal,
each walk supplies a point on the projected edge through which the sum
of the two distances is at most the walk length. Minimize that sum on
the compact edge, then take the infimum over walks. The triangle
inequality gives equality

$$
d(x,y)=d(x,z)+d(z,y).
$$

For a point represented on both sides the left side vanishes. Thus it
lies on the projected edge, even if the entire edge collapsed. This
identifies the intersection needed for [metric gluing](Gluing.lean).
Induction over the triangulation now proves the comparison on the
quotient. No minimizing walk in the raw space is assumed.

## The weighted product

Let $\lambda_k>0$ and write $Y=\prod_k Z_k$. The wrapper in
[WeightedMetric](WeightedMetric.lean) equips dependent tuples with

$$
d_Y(x,y)^2=\sum_k\lambda_k d_k(x_k,y_k)^2 .
$$

Cauchy–Schwarz proves the triangle inequality. Positivity makes the
distance separate points. Packing an ordinary tuple is continuous and
surjective, so compact factors give a compact product. Each projection
satisfies $\sqrt{\lambda_k}\,d_k(x_k,y_k)\le d_Y(x,y)$.

For $p_k(t)$ the factor segment with endpoints $a_k,b_k$, let
$p(t)=(p_k(t))_k$. The factor speed formulas give
$d_Y(p(s),p(t))=|s-t|d_Y(a,b)$. Multiplying each quadratic comparison
by $\lambda_k$ and summing yields

$$
d_Y(z,p(t))^2\le(1-t)d_Y(z,a)^2+t d_Y(z,b)^2
-t(1-t)d_Y(a,b)^2.
$$

This is the project's [CAT(0) definition](IntrinsicCAT.lean). The
metric and comparison work for unnormalized positive weights as well.
When $\sum_k\lambda_k=1$, Cauchy–Schwarz gives the estimate used for
averaging

$$
\sum_k \lambda_k d_k(x_k,y_k)\le d_Y(x,y).
$$

## Pullback and induction

Task C makes the corner tuple map nonexpanding. The [intrinsic
extension theorem](PositiveRealization.lean) supplies $G:X\to Y$.
On each original tight side, the endpoint distance is unchanged.
Nonexpansion bounds the two distances to an intermediate point from
above, and their sum is bounded below by the endpoint distance.
Equality follows in both bounds. CAT(0) uniqueness identifies the
point with the product segment at the original parameter. The proof
also works at endpoint distance zero and on the directed side from
the last corner to the first.

The [pullback](ProductPullback.lean) uses the same map for every cut,

$$
\phi(x)=\sum_k\lambda_k\phi^k((Gx)_k).
$$

It preserves unit mass and nonnegativity. The factor values agree
at corners and along the prescribed side traces. Linearity of each
signed cut functional and the mean estimate give, with $K=2/\sqrt3$,

$$
N_b(\phi(x)-\phi(y))
\le K\sum_k\lambda_k d_k((Gx)_k,(Gy)_k)
\le Kd_Y(Gx,Gy)\le Kd_X(x,y).
$$

The [induction](DiskInduction.lean) varies the disk and labeling while
fixing the label metric. The last index $n$ represents $n+1$ corners.
Every positive disk has $n\ge2$, so there are no smaller positive
cases to supply for a triangle. The [previous reduction](DiskReduction.lean)
then applies at the full size to weakly oriented presentations.

### Exact scope

The final statement assumes a [triangulated abstract polygon](PolygonPatterns.lean),
a placement with nonnegative oriented areas on ordered faces, a positive
ultrametric on $q\ge2$ labels, and a possibly repeated labeling with
$b(\ell_i,\ell_j)\le d_X(i,j)$ for every corner pair. It supplies one
continuous probability map on the **intrinsic metric quotient**, exact
at all corners and affine on all tight boundary sides. The
[`QuotientWeights` predicate](QuotientWeights.lean) quantifies over
all cuts. The theorem also states the cut-norm bound explicitly.

The result concerns disks in this formal representation. Passing from
a finite planar site set to an extension on the entire Euclidean plane,
with every eligible segment prescribed, is still open in the project.
[Theorem 1.1](Theorem11.lean) and the Gilbert–Pollak consequence are
outside this verification.

## Verification and examples

Build with the instructions in [README.md](README.md). From the project
root run `lake env lean ProductAudit.lean` for the new [audit](ProductAudit.lean)
and `lake env bash verification/replay.sh` for the additional kernel
check. Replay requires Bash and Python 3. The [test module](ProductChecks.lean)
checks unequal weights, a collapsed edge, repeated labels, and a
nonconstant closing edge. In the unequal-weight case the factors are
a segment and a singleton. The two factor distances are $1,0$, the
weights are $1/4,3/4$, and the mean and product distances are $1/4,1/2$.
The projection onto the segment expands this pair.

All ten new modules and nine earlier dependencies compiled again with
warnings treated as errors in a separate directory. Other dependencies
used their previously checked object files. The new audit reproduced
byte for byte. Its 94 declarations include 71 theorems. The only
axioms reported for `task_D` and `disk_coordinates` were `propext`,
`Classical.choice` and `Quot.sound`.

The additional [kernel replay](verification/ReplayProject.lean) checks
the compiled proof and definition constants in import order, using
Lean's `Environment.replay` over external imports. It covered all 250
project modules and 4,606 distinct safe, nonpartial constants, including
generated auxiliaries. The [log](verification/kernel-replay.txt) records
duplicate entries and exclusions under Lean's replay convention.
External Lean and Mathlib imports are trusted. The check does not
establish that the definitions capture every intended informal claim.

The following examples compile as one file.

```lean
import ProductChecks
open UltrametricPotentials UltrametricPotentials.Moments
open Intrinsic Flip Collapse Present Realize Vary

variable {n q : ℕ} {X : Model n} {T : Pattern n} {p : Config}
  {D : LabelMetric q} {lab : Fin (n+1) → Fin q}

example (A : DiskAverage X D lab) :
    CompactSpace A.Product ∧ Nonempty (CAT A.Product) :=
  ⟨A.productCompact, ⟨A.productCAT⟩⟩

example (A : DiskAverage X D lab) (x y : A.Product) :
    dist x y ^ 2 = ∑ k, A.weight k * dist (x.val k) (y.val k) ^ 2 :=
  A.product_sq x y

example (A : DiskAverage X D lab) (x y : A.Product) (t : ℝ) (k : Fin A.count) :
    (A.productCAT.seg x y t).val k = (A.factorCAT k).seg (x.val k) (y.val k) t :=
  A.product_segment x y t k

example (lower : ∀ x y, costs D lab x y ≤ cornerDist X.pattern.faces n X.p x.val y.val) :
    ∃ (A : DiskAverage X D lab) (G : X.Space → A.Product),
      A.Extension G ∧ CoordinateMap X D lab (A.blendMap ∘ G) :=
  product_step lower (all_smaller n D)

example (ok : Oriented T.faces p)
    (lower : ∀ x y, costs D lab x y ≤ cornerDist T.faces n p x.val y.val) :
    ∃ φ, QuotientWeights T D lab (tightRim T p D lab) p φ := by
  obtain ⟨φ,h,_,_⟩ := disk_coordinates ok lower
  exact ⟨φ,h⟩
```
