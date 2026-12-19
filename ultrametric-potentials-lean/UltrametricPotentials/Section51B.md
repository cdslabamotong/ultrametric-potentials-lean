# Draft 4, Sections 5.1–5.2 · Compactness and selection

**The normalized admissible family is compact, including its degenerate
presentations.** Every nonempty such family has a minimizer of the weighted
sum of squared intrinsic corner distances. Among all minimizers one can
minimize the squared distance from corner 0 to corner 2.

The central theorems are [section_5_1_compact](CompactPresentations.lean)
and [exists_selected](SelectedMinimum.lean). Their namespace is
`UltrametricPotentials.Moments.Present`. The [counterexample](FlatLimit.lean)
shows that restricting the compactness assertion to strictly positive faces
would make it false.

## Reusable Lean statements

Here `n` denotes the last index. The manuscript has one more corner than
this index. The example below is compiled as a separate Lean file.

```lean
import FlatLimit
open UltrametricPotentials UltrametricPotentials.Moments
open UltrametricPotentials.Moments.Present
open UltrametricPotentials.Moments.Perturb

variable {n : ℕ} {b cap w : Moments.Table} {T : Pattern n} {p : Vary.Config}

example : IsCompact (family n b cap) := section_5_1_compact n b cap

example (h : Admissible T b cap p) :
    ∃ z : Presentation n, Winner b cap w z ∧ Selected n b cap w (table z) (z.2 0) :=
  exists_with_fan_comparison h w

example (h : (family n b cap).Nonempty) :
    ∃ z ∈ family n b cap, ∀ y ∈ family n b cap,
      objective n w (table z) ≤ objective n w (table y) ∧
      (objective n w (table y) = objective n w (table z) →
        table z 0 2 ^ 2 ≤ table y 0 2 ^ 2) := by
  obtain ⟨z,hz⟩ := exists_selected h w
  exact ⟨z,hz.1,fun y hy => hz.compare (T:=y.1) (p:=y.2) hy.2⟩

example : ¬ IsCompact FlatLimit.positive := FlatLimit.not_compact

variable {X : Type*} [MetricSpace X] {D : X → Plane} {C : Finset X}
  {F : Finset (Set X)} {v : ℕ → X} {R : Triangulation (D ∘ v) n}
  {z : Presentation n}

example (h : Winner b cap w z) (M : Indexed D C F v R)
    (a : Matches D v F z.1) (same : ∀ i ≤ n, D (v i) = z.2 i)
    (size : 3 ≤ n) (pos : PositiveWeights n w) : Active n b (corners v) :=
  h.active M a same size pos
```

## What is compact

A pattern splits the interval of corner indices at the triangle incident to
its base, then recursively splits the two remaining intervals. An interval
consisting of a single side contributes no triangle. This is the definition
of polygonal triangulation used in [PolygonPatterns](PolygonPatterns.lean).
Each face is a three-element subset of the finite corner set. The set of
patterns embeds in its double power set. The proof supplies both the
closing edge and each consecutive edge.

In a fixed pattern each face has nonnegative signed area in cyclic order.
For every pair $i<j$ we require $d(i,j)\ge b_{ij}$. On each boundary side
we also require $d(i,j)\le c_{ij}$. Distances come from the abstract walks
of [Section 5.1](Section51.md). The same test works when a triangle
collapses to a point or segment.

Placements in this project are functions from all natural numbers to the
plane. [RootNormalization](RootNormalization.lean) subtracts the first
position on the active indices and sets unused positions to zero.
The latter step removes an unbounded factor that carries no geometric
data. Lean proves invariance of the entire walk pseudometric, including
distances of points inside faces. Every feasible placement therefore has
a normalized representative.

For a boundary edge its intrinsic length equals the Euclidean length of
its development. The straight step supplies the upper bound, and
development of any walk gives the lower bound. Starting at the origin
and adding consecutive lengths gives
$$
\|p_i\|_2\le \sum_{j<i}c_{j,j+1}\le \sum_{j<n}|c_{j,j+1}|.
$$
[BoundaryBounds](BoundaryBounds.lean) uses the resulting radius to put
each coordinate in a compact closed ball. Signed areas are continuous
polynomials. Each intrinsic distance is continuous by the earlier
$2F\varepsilon$ estimate. Thus the normalized feasible set for each
pattern is a closed subset of a compact product. The finite union over
the discrete set of patterns proves compactness. The family may be empty.

[CompactLimits](CompactLimits.lean) also proves that any feasible normalized
sequence has a subsequence with one fixed pattern, convergent positions,
an admissible limit and uniform convergence of every distance on the
abstract disk. The set of squared-distance vectors of **all** admissible
presentations is compact. Section 6.1 still needs the corresponding
closedness result for disks carrying the required coordinate maps.

## How selection is used

1. Minimize $Q=\sum_{i<j}w_{ij}d(i,j)^2$ on the compact family.
2. Intersect the family with the closed level set of the minimum.
   Minimize $d(0,2)^2$ on that nonempty compact subset.
3. Use normalization to compare the selected presentation with every
   admissible placement, including placements with other roots or
   triangulations. [FanSelection](FanSelection.lean) verifies that this
   gives the precise comparison against feasible fans used in Section 5.4.

The existence proof works for arbitrary real weights. The later
active-diagonal argument uses strictly positive weights. The tie-break
is applied even to three corners in the Lean implementation. Draft 4
requires it only from four corners onward. No uniqueness is asserted.

`exists_for_input` uses an admissible initial presentation to set the caps.
`exists_from_indexed` uses the metric of a matching indexed input disk
directly and compares the new minimum with the input. `Winner.transfer`
shows that another weakly oriented presentation with the same corner table
also gives a selected minimum after normalization. The [reduction proof](Section51C.md) verifies metric preservation for the proposed flips.

## Link to the positive-disk argument

The local variation proof works on a metric space with an indexed
triangulated disk. The compactness proof works with abstract faces.
`Matches` requires that the physical cells be positive triangles with
the listed ordered corners and that every abstract face occur.

* [CornerCharts](CornerCharts.lean) constructs a consistent barycentric
  coordinate map on an indexed disk. It maps every physical face onto
  its abstract simplex.
* [SharedFaces](SharedFaces.lean) proves injectivity. For two equal
  barycentric vectors, all nonzero coordinates belong to both faces.
  Replace the unused vertices by one shared vertex. The resulting convex
  combination lies in the intersection because geodesics are unique.
  Each face develops isometrically, so both points coincide there.
* [PresentationMetric](PresentationMetric.lean) transports walks both
  ways with unchanged cost under every facewise affine placement, including
  collapsed placements. This proves equality of the corner distance tables.
* [RealizedSelection](RealizedSelection.lean) derives the local and fan
  comparisons. For a matching positive indexed realization of a selected
  minimum with at least four corners and positive weights, `Winner.active`
  gives a tight diagonal. With ultrametric bounds, `Winner.visible`
  gives a visible tight diagonal.

The statements in this section take the indexed realization as an input.
[Positive realization](PositiveRealization.md) now constructs it for every
strictly positive presentation and applies both conclusions directly. The
[following proof](Section51C.md) verifies the reduction of degenerate faces.

## A check on the weak area inequality

Take the triangle $(0,0),(1,0),(2,t)$ for $0\le t\le 1$. Give all
distinct pairs the ultrametric lower bound 1. Take the caps from $t=1$.
The squared side lengths are $1$, $1+t^2$ and $4+t^2$, so every triangle
in this family is admissible. Its signed double area is $t$.

If the strictly positive family were compact, its double area would have
a positive minimum $a$. Choosing $t=\min(1,a/2)$ gives a smaller positive
area, a contradiction. The case $t=0$ is admissible in the closed family.
[FlatLimit](FlatLimit.lean) proves these statements with the same definitions
as the general theorem. This argument concerns compactness and makes no
claim that a chosen minimum must degenerate.

## Reproduction

Follow the [build instructions](README.md) with Lean and Mathlib 4.19.0.
Run `lake env lean CompactnessAudit.lean` for the statements, assumptions
and axiom dependencies of all 96 new theorems. The report is in
`compactness-audit-output.txt`. The seven reports cover 880 distinct
declarations. This remains a partial verification of Draft 4.
