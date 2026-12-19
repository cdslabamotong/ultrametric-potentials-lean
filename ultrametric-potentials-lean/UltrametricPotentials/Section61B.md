# Draft 7, Section 6.1 · A good minimizer for positive weights

**Task B is verified in Lean 4.19.0 under the smaller-disk induction
hypothesis.** The existence statement also extends to nonnegative
coefficients. These results supply the inequalities used in the
separation argument.

All Lean names below are relative to `UltrametricPotentials.Moments.Flip`.
Source links refer to the accompanying project archive.

## Statement and assumptions

Let $X$ be a positive input disk with ordered corner occurrences
$0,\ldots,n$. Here $n$ is the last index in Lean. The manuscript counts
$n+1$ corners. Let $b$ be a positive ultrametric on a fixed set of
$q\ge 2$ labels, and let $\ell$ assign a label to each occurrence.
Labels may repeat. Assume the input is admissible,

$$
 b(\ell_i,\ell_j)\le d_X(i,j)\qquad(0\le i,j\le n).
$$

The family $\mathcal A$ ranges over all triangulations and normalized
weakly oriented placements satisfying these lower bounds and the input
upper bounds on boundary sides. It includes collapsed faces. The
prescribed set $J$ consists of the directed sides tight in $X$, including
the closing side if tight. A disk is good when a single probability
coordinate map on its intrinsic quotient has the required vertex values,
the affine traces on $J$, and cut-norm Lipschitz constant at most
$2/\sqrt3$.

The hypothesis [`SmallerCoordinates n D`](SelectedCoordinates.lean)
requires the disk theorem for every admissible **positive** disk with
fewer than $n+1$ corners, using the same label metric and any labeling.
It includes the affine traces on the smaller disk's tight sides.

For every $a_{ij}>0$, let

$$
 Q_a(Z)=\sum_{0\le i<j\le n} a_{ij}\,d_Z(i,j)^2.
$$

[`task_B_good_minimizer`](GoodMinimum.lean) proves existence of a good
$Z_*$ minimizing $Q_a$ over the **whole** admissible family. Among the
minimizers it also minimizes $d_Z(0,2)^2$. This tie-break is redundant
for the triangle argument. Selection compares with unnormalized
competitors too, so $Q_a(Z_*)\le Q_a(X)$ without a normalization
assumption on $X$.

The stronger [`winner_solution`](GoodMinimum.lean) supplies a map on
**every selected minimum** with traces on every side tight there.
[`winner_good`](GoodMinimum.lean) restricts the requirement to $J$.
The stronger result uses minimality and positive weights. An arbitrary
limit field from [A3](Section61A3.md) can fail a newly tight trace.

## Proof and the induction issue

1. **Existence of a selected minimum.** The input supplies a competitor.
   [`exists_from_competitor`](SelectedMinimum.lean) minimizes on the
   compact normalized family, then minimizes the tie-break on the first
   minimum level. There is no assumption that a good disk exists.
2. **Positive disks.** For three corners all pairs are sides. The
   condition on slack diagonals holds vacuously. The stationarity result
   [`angles_and_sides`](MinimumEquilibrium.lean) forces every side to
   be tight. [`WinnerTriangle.lean`](WinnerTriangle.lean) identifies the
   triangle with the intrinsic disk and transfers the Section 3 map.
   At four or more corners [`selected_coordinates`](SelectedCoordinates.lean)
   uses the inserted tight diagonal, the two smaller disks, and gluing.
3. **Smaller pieces.** [`reduction_step`](CollapsedFaces.lean) separates
   the zero-edge and flat boundary reductions from the same-size case.
   The original metric quotient witnesses the inherited lower bounds.
   If the original recursive disk has $n-1$ faces, a smaller one has
   strictly fewer. After further reduction a positive piece with $s$
   faces has last corner index $s+1\le n-1$. [`shorter_disks`](ShorterDisks.lean)
   checks this inequality and handles segments and points through the
   existing base case. This step uses the general reduction only after
   the strict decrease.
4. **Same-size flips.** A positive disk reached by a sequence of flips
   can have the original number of corners. Applying the induction
   hypothesis there would be circular. [`restore_reduced`](WinnerRoute.lean)
   reopens the disk at occurrence zero and recovers the original
   numbering. Distinct occurrence indices remain distinct symbols even
   when their labels agree. Transporting the short quotient maps in both
   directions gives equality of every intrinsic corner distance.
   [`reduced_winner`](WinnerRoute.lean) therefore preserves feasibility,
   the primary objective, and the tie-break. The positive selected-minimum
   theorem applies to this new presentation.
5. **Return to the original disk.** [`route_solution_iff`](WinnerTransfer.lean)
   transports the solution in either direction, including side parameters
   and collapsed sides. The result lives on the original metric quotient.
   Each side tight in $X$ has equal cap and lower bound, so it is tight
   in every admissible competitor.

## The inequality before separation

Write $q(Z)=(d_Z(i,j)^2)_{i<j}$ and let $\mathcal B$ be the set of such
vectors for good members of $\mathcal A$. [`objective_dot`](PositiveCoefficients.lean)
checks that each unordered occurrence pair appears once. The result
[`good_support_positive`](PositiveCoefficients.lean) gives

$$
 \min_{b'\in\mathcal B}a\cdot b'\le a\cdot q(X)
 \quad\text{for every }a>0.
$$

**Extension to $a\ge0$.** The all-ones vector proves nonemptiness.
By [A4](GoodFamily.lean), choose $b_*\in\mathcal B$ minimizing
$a\cdot b'$. For $\varepsilon>0$ take a good global minimizer $Z_\varepsilon$
for $a+\varepsilon\mathbf 1$. For every admissible competitor $Y$,

$$
 a\cdot b_*
 \le a\cdot q(Z_\varepsilon)
 \le (a+\varepsilon\mathbf 1)\cdot q(Z_\varepsilon)
 \le (a+\varepsilon\mathbf 1)\cdot q(Y).
$$

The middle inequality uses nonnegativity of squared distances. Let
$\varepsilon\downarrow0$ on the right. [`good_minimum_nonneg`](NonnegativeCoefficients.lean)
gives existence of a good global minimizer, even for zero coefficients.
[`good_support_nonneg`](NonnegativeCoefficients.lean) records the bound
against $X$. This argument does not assert that every selected minimum
for weights with zero entries is good.

## Exact checks

- [A forced collapse](MinimumChecks.lean) starts with the positive triangle
  $(0,0),(1,0),(2,1)$ labeled $1,0,1$, with unit distance between labels.
  The placement $(0,0),(1,0),(0,0)$ realizes every lower bound. Lean
  proves that it is selected for all strictly positive coefficients,
  that it is good, and that no selected minimum for this input is positive.
- [A positive minimum](EquilateralMinimum.lean) uses the unit equilateral
  triangle with three different labels at unit mutual distance. Lean
  proves selection for all positive coefficients and constructs the
  coordinate map through the tight triangle theorem.

There is no smaller polygon hypothesis in either example. The bound
$m<2$ contradicts the minimum last index of a polygon in Lean.

## Reproduction and scope

Build as in [README.md](README.md) and run `lake env lean GoodMinimumAudit.lean`.
The [audit](GoodMinimumAudit.lean) lists 54 new declarations, including
47 theorems. The report is `good-minimum-audit-output.txt`. The
following applications compile together as one file.

```lean
import EquilateralMinimum

open UltrametricPotentials UltrametricPotentials.Moments
open Flip Collapse Present Realize Vary

variable {n q : ℕ} {X : Model n} {D : LabelMetric q}
  {lab : Fin (n+1) → Fin q}

example (lower : ∀ x y, costs D lab x y ≤ cornerDist X.pattern.faces n X.p x.val y.val)
    (ih : SmallerCoordinates n D) (a : PairVector n) (ha : ∀ e, 0 < a e) :
    ∃ z ∈ goodFamily D lab (inputCaps X) (inputSides X D lab),
      IsMinOn (fun y => dotProduct a (squares y))
        (family n (occurrenceCosts D lab) (inputCaps X)) z ∧
      dotProduct a (squares z) ≤ dotProduct a (squares (X.pattern,X.p)) :=
  task_B_vector lower ih a ha

example (lower : ∀ x y, costs D lab x y ≤ cornerDist X.pattern.faces n X.p x.val y.val)
    (ih : SmallerCoordinates n D) (a : PairVector n) (ha : ∀ e, 0 ≤ a e) :
    ∃ b ∈ goodSquares X D lab, IsMinOn (dotProduct a) (goodSquares X D lab) b ∧
      dotProduct a b ≤ dotProduct a (squares (X.pattern,X.p)) :=
  good_support_nonneg lower ih a ha

example : ∃ φ, CoordinateMap MinimumCheck.equilateralDisk MinimumCheck.discreteThree id φ :=
  MinimumCheck.equilateral_coordinates
```

**Next step.** Prove that the inequalities for all nonnegative $a$
imply $q(X)\in\operatorname{conv}(\mathcal B)+\mathbb R_{\ge0}^{\binom{n+1}{2}}$.
This gives a finite convex combination dominated by $q(X)$ in every
coordinate. The separation argument, the product construction, and the
general disk and plane theorems remain to be verified.
