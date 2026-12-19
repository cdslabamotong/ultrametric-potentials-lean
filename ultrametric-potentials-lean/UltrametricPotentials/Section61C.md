# Draft 7, Section 6.1 · Simultaneous domination of squared distances

**Task C is verified in Lean 4.19.0 under the induction hypothesis for
shorter lists.** There is one finite collection of good disks and one
choice of positive weights that works for every corner pair. For $N$
corner occurrences, at most $1+N(N-3)/2$ disks suffice.

Names below are relative to `UltrametricPotentials.Moments.Flip`.
Source links refer to the accompanying project archive.

## The theorem

Let $X$ be a positive input disk with $N\ge 3$ corner occurrences.
Write $\ell_i$ for their labels in a fixed positive ultrametric on
$q\ge 2$ labels. Repeated labels are allowed. Assume
$b(\ell_i,\ell_j)\le d_X(i,j)$ for all occurrences. The separate
hypothesis [`SmallerCoordinates`](SelectedCoordinates.lean) assumes
the coordinate theorem for admissible positive disks with strictly fewer
corners and any labeling in this same label space.

The candidate family uses the same lower bounds and the input distances
as upper bounds on the boundary sides. Candidates may have collapsed
faces. A candidate is good if its intrinsic metric quotient admits a
single probability coordinate map with cut-norm Lipschitz constant at
most $2/\sqrt3$, the required corner values and affine traces on the
directed sides tight in $X$. Denote those prescribed sides by $J$.

[`task_C`](DiskAverages.lean) proves that there are good disks
$Z_1,\ldots,Z_m$ and real numbers $\lambda_1,\ldots,\lambda_m$ such that

$$
1\le m\le 1+\frac{N(N-3)}2,\qquad
\lambda_k>0,\qquad \sum_{k=1}^m\lambda_k=1,
$$

and

$$
\boxed{\displaystyle
\sum_{k=1}^m\lambda_k\,d_{Z_k}(i,j)^2 \le d_X(i,j)^2
\quad\text{for every } i,j.}
$$

The quantifiers over $m$, the disks and the weights come before the
quantifiers over $i,j$. This order permits the single weighted product
in Section 6.2. Lean uses $n=N-1$ as the last index. The bound in the
source is therefore `(n+1)*(n-2)/2 + 1` with natural number division.

## Separation

Write $Q(Z)=(d_Z(i,j)^2)_{i<j}$, $x=Q(X)$ and
$\mathcal B=\{Q(Z):Z\text{ is good and admissible}\}$. The two inputs are
[compactness of $\mathcal B$](GoodFamily.lean) and
[the nonnegative coefficient inequality](NonnegativeCoefficients.lean),

$$
\forall a\ge0\quad\exists v\in\mathcal B\qquad a\cdot v\le a\cdot x.
$$

Set $H=\operatorname{conv}(\mathcal B)$ and
$U=H+\mathbb R_{\ge0}^{\binom{N}{2}}$. [`good_upper_closed`](GoodHull.lean)
proves $U$ closed and convex. In finite dimension Carathéodory's theorem
bounds the number of points in a convex combination by dimension plus
one. For each possible length $r$, the image of the compact set
$\Delta_r\times\mathcal B^r$ under the weighted-sum map is compact.
Taking the finite union proves [compactness of $H$](HullCompact.lean).

The proof of [`strict_separator`](OrthantSeparation.lean) constructs
the separating vector explicitly.

1. For $c\in H$, the closest point to $x$ among $y\ge c$ is given by
   $y_i=\max(x_i,c_i)$. Minimize the resulting continuous squared
   distance over $H$. This produces a [nearest point](NearestUpper.lean)
   $y\in U$ with $y\ge x$.
2. Put $a=y-x$. Then $a\ge0$. For $z\in U$ and $0<t<1$, the segment
   point $y+t(z-y)$ lies in $U$. The change in squared distance is
   $t(2a\cdot(z-y)+t\|z-y\|_2^2)$. A negative linear term would violate
   minimality for small positive $t$. Thus $a\cdot y\le a\cdot z$.
3. If $x\notin U$, then $a\cdot y-a\cdot x=\|y-x\|_2^2>0$. Applying
   the coefficient inequality to this $a$ contradicts the preceding
   bound, since $\mathcal B\subseteq U$.

Hence [`good_hull_membership`](GoodHull.lean) supplies $x\in U$.
Equivalently, a single vector $c\in H$ satisfies $c\le x$
coordinatewise.

## Why only the diagonals count

Every boundary-side upper bound already holds in each candidate.
Project $c$ onto the coordinates of the diagonals. Linear projection
commutes with taking convex hulls. Apply Carathéodory's theorem in the
projected space, discard zero weights and choose a good disk realizing
each projected vector. This preserves the chosen diagonal averages.
Every weighted side inequality follows separately from the side caps
and the unit sum of the weights.

[`diagonal_card`](DiagonalCount.lean) counts $N(N-3)/2$ diagonals.
[`diagonal_average`](GoodHull.lean) gives the projected combination.
[`average_all_pairs`](DiskAverages.lean) restores every side, reversed
pair and equal-index pair. The closing side uses the cap at $(0,n)$.

| Corner occurrences | Diagonals | Upper bound on disks |
|---:|---:|---:|
| 3 | 0 | 1 |
| 4 | 2 | 3 |
| 5 | 5 | 6 |
| 6 | 9 | 10 |

These are upper bounds. No claim of optimality is needed.

## Data for Section 6.2

[`task_C_with_maps`](AverageMaps.lean) selects an actual map on each
factor. The structure `DiskAverage` records those maps, their common
constraints, the normalized placements, and the weights. For the tuple
of copies $v_i$ of each corner, `DiskAverage.corners_short` proves

$$
\sqrt{\sum_k\lambda_k d_{Z_k}(v_i^k,v_j^k)^2}\le d_X(i,j).
$$

For each $(i,j)\in J$ the cap and lower bound coincide in every factor.
[`DiskAverage.corners_tight`](AverageMaps.lean) proves equality above,
and `DiskAverage.trace` records the affine trace at every parameter,
including on the closing side if prescribed.

The weighted expression still needs a metric and CAT(0) product theorem
on the full tuple space, with compactness and a proof covering the
degenerate factors. Extending the tuple map to all of $X$ and pulling
back the probability maps remain separate steps. The general disk and
plane extension theorems remain open in this formalization.

## Verification and examples

[AverageChecks.lean](AverageChecks.lean) tests a two-vector example
where a single vector cannot work, the zero-dimensional projection for
triangles, the quadrilateral bound, and a repeated-label input. In the
two-vector example $(2,0)$ and $(0,2)$ meet the target $(1,1)$ with
equal weights. This example tests the abstract convex argument.

Build as in [README.md](README.md) and run `lake env lean AverageAudit.lean`.
The [audit](AverageAudit.lean) covers 63 new declarations, including
48 theorems. Its output is `average-audit-output.txt`. The following
examples compile together as a separate Lean file.

```lean
import AverageChecks

open UltrametricPotentials UltrametricPotentials.Moments
open Flip Collapse Present Realize Vary
open scoped Pointwise

variable {n q : ℕ} {X : Model n} {D : LabelMetric q}
  {lab : Fin (n+1) → Fin q}

example (lower : ∀ x y, costs D lab x y ≤ cornerDist X.pattern.faces n X.p x.val y.val)
    (ih : SmallerCoordinates n D) :
    squares (X.pattern,X.p) ∈ convexHull ℝ (goodSquares X D lab) + Set.Ici 0 :=
  good_hull_membership lower ih

example (lower : ∀ x y, costs D lab x y ≤ cornerDist X.pattern.faces n X.p x.val y.val)
    (ih : SmallerCoordinates n D) :
    ∃ A : DiskAverage X D lab, ∀ i ≤ n, ∀ j ≤ n,
      A.weightedDist (A.tupleCorner i) (A.tupleCorner j) ≤ dist (X.mark i) (X.mark j) := by
  obtain ⟨A⟩ := task_C_with_maps lower ih
  exact ⟨A, fun _ hi _ hj => A.corners_short hi hj⟩

example (A : DiskAverage X D lab) {i j : ℕ} (h : (i,j) ∈ inputSides X D lab) :
    ∑ k, A.weight k * table (A.disk k) i j ^ 2 = inputCaps X i j ^ 2 :=
  A.side_sum h

example : ¬ ∃ v ∈ AverageCheck.two, v ≤ AverageCheck.target :=
  AverageCheck.no_single
```
