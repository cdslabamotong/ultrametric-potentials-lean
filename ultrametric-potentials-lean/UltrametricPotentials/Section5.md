# Lemma 5.1 of Draft 3 · Moments across a cut

**Every corner angle is strictly between zero and π.** The angle here
is the sum of the incident triangular sectors in radians. Lean proves
this from a single indexed positive disk, a symmetric equilibrium stress,
positive stress on visible diagonals and zero stress on invisible ones.
The stresses of boundary sides may have **either sign**.

The proof follows the moment identity (5.4) on page 11. It replaces the
paragraph tracking the local side of the cut by a finite induction through
the triangulation. It does not require injectivity of the development.

## Using the theorem

The namespace is `UltrametricPotentials.Moments`. See [Lemma51.lean](Lemma51.lean)
for the three entry points. The following is a complete Lean example.

```lean
import Lemma51
open UltrametricPotentials UltrametricPotentials.Moments

example {X : Type*} [MetricSpace X] {n : ℕ} {C : Finset X} {F : Finset (Set X)}
    {v : ℕ → X} {D : X → Plane} {T : Triangulation (D ∘ v) n} {σ : Moments.Table}
    (M : Indexed D C F v T) (size : 2 ≤ n)
    (bal : Equilibrium (D ∘ v) n σ) (stress : VisibleStress D C v n σ) :
    ∀ a, ∀ ha : a ≤ n, 0 < cornerAngle M size a ha ∧ cornerAngle M size a ha < Real.pi :=
  lemma_5_1 M size bal stress
```

| Theorem | Inputs in addition to the indexed disk and its size |
| --- | --- |
| `lemma_5_1` | Equilibrium and the signs expressed using geometric visibility |
| `clear_lemma_5_1` | Equilibrium and equivalent signs expressed using intermediate corners |
| `routed_lemma_5_1` | Positive pair weights and vanishing first variation for the coefficients computed from the routes and side corrections |

## What the disk supplies

The paper numbers N corners from 0 to N−1. Lean uses n = N−1, so n ≥ 2
and only indices 0 through n occur in the sums. Write pᵢ = D(vᵢ).
The occurrences vᵢ are distinct in the intrinsic metric space X.
Their images need not be distinct across different sheets.

* [PolygonMetric.lean](PolygonMetric.lean) supplies the Section 4 metric
  model `Intrinsic.Polygon`. Its cells develop isometrically to convex
  sets and have the incidence and length metric described in
  [the earlier guide](Section4.md). Lean derives unique geodesics and
  proves that a geodesic can bend only at a marked corner.
* [CutTriangulation.lean](CutTriangulation.lean) records the boundary
  order. The edge 0n is present. Each edge lr with l+1 < r has a split
  l < k < r into edges lk, kr with positive oriented face lkr.
* [IndexedDisk.lean](IndexedDisk.lean) links the two descriptions.
  The list gives exactly the marked corners. Edge indices are bounded
  on the right and the two ends of each increasing edge share a cell.
  No cell can contain both a corner strictly between l,r in the order
  and another strictly outside that interval when lr is an edge.
  Three different marked corners of one cell develop noncollinearly.
  Each point common to two different cells lies between two shared
  marked corners, with equality allowed for a shared vertex.

These are inputs for a realized disk. The project does not construct
the metric quotient from a list of triangle gluings or automatically
certify that such a list supplies `Indexed`. For an ordinary positive
triangulation these conditions describe the closed triangles, their
common subfaces and the noninterleaving of boundary indices.

## Why the visibility test is intrinsic

A point lies strictly between x and y when it differs from both and
its two distances add to d(x,y). Write **clear** for a pair with no
marked point strictly between it. An edge is clear because its endpoints
share a convex cell, and a third marked point on the segment would
violate noncollinearity in that cell.

[VisibleChord.lean](VisibleChord.lean) defines the boundary as the
marked corners and all open geodesic sides between cyclic neighbors.
`Indexed.visible_iff` proves that a nonconsecutive pair is clear if and
only if its geodesic develops straight and its open part avoids that
boundary. The difficult direction is exclusion of an open side.

Renumber so the side is 0n and suppose z on its open part is also inside
a clear chord. Let k be the third vertex of the face on 0n. Take signed
height from the line through pₙ,p₀, positive at pₖ. Any endpoint of the
chord other than 0 or n must have positive height. For an endpoint in
the interval (0,k), the path to z must meet the open edge 0k. Indeed,
the cell of side 0n containing z lies outside this interval. If z also
belonged to a cell of the other color, it would itself be on the open
edge 0k, contradicting its zero height. Otherwise the path has to change
colors before z. Height at the change is strictly positive, so affineness
and zero height at z give positive height at the endpoint. The interval
(k,n) uses kn in the same way. At least one endpoint is different from
both 0,n since the pair is a diagonal. The height at every interior point
of the chord is consequently positive, a contradiction.

## A finite proof of the cut signs

### 1. Get oriented crossings from unsigned incidence

Write A(a,b,c) = det(b−a,c−a) and Fᵢⱼ(z) = A(pᵢ,pⱼ,z). If a clear
chord goes from l < i < r to j outside [l,r], then it meets the
open edge lr. To prove this, color a cell by whether it contains a
corner in (l,r). The endpoints belong only to opposite colors.
The finite closed cover of the connected path has a point shared by
both colors. This point cannot be marked. The common subface must have
the two endpoints l,r by the order condition. Straightness gives
intersection in the open segments after development.
See `change_cell` and `Indexed.exit` in
[IndexedDisk.lean](IndexedDisk.lean) and [IntrinsicMoments.lean](IntrinsicMoments.lean).

The orientation follows from the intersection data. In
`Exit.signs`, split the edge lr at k. For i = k the positive area
of lkr and the two open segment parameters give

    Fᵢⱼ(pₗ) > 0,     Fᵢⱼ(pᵣ) < 0.

For i < k, induction on lk gives the first sign. The affine function
vanishes at an interior point of lr, forcing the second sign.
For i > k, use kr first. Reversing the chord reverses the inequalities.
The calculations are in [MomentPlane.lean](MomentPlane.lean) and
[CutTriangulation.lean](CutTriangulation.lean).

### 2. Find a boundary cut if a spoke reaches or passes a half turn

Use the counterclockwise indexing of the positive faces. Set

    Hᵢ = A(p₀,p₁,pᵢ),     q(t) = p₀ + t(p₀−p₁).
    Fᵢⱼ(q(t)) = Fᵢⱼ(p₀) + t(Hⱼ−Hᵢ).

Suppose r is the first index greater than 1 joined to 0 by an edge
with Hᵣ ≤ 0. This includes r = n. Split 0r at k. Face positivity rules
out k = 1. Minimality gives Hₖ > 0. The ray hits kr at a positive time,
at fraction Hₖ/(Hₖ−Hᵣ) along the edge.

In general, on reaching lr with Hₗ > 0 ≥ Hᵣ, stop at pᵣ if Hᵣ = 0,
or at the side if r = l+1. Otherwise split lr at b. Continue to lb
if Hᵦ ≤ 0 and to br if Hᵦ > 0. Face positivity puts the next hit strictly
later. The index interval shortens at every step.

The condition `Above` says that all clear chords from 0 to indices
through l end at nonnegative height. It holds initially through k by
the preceding fan. In a right step, a clear spoke to any skipped
intermediate index meets lb, whose endpoints have nonnegative height.
The spoke therefore has nonnegative height too. This also extends
the bound up to an exact vertex hit.
See [CutRay.lean](CutRay.lean) and [CutExit.lean](CutExit.lean).

### 3. Keep the sign when the cut passes to another triangle

[CutHistory.lean](CutHistory.lean) proves two assertions at the current
hit of lr at time t. Take a clear chord with 0 < i < j.

1. If its endpoints strictly interleave l,r, some u ≤ t satisfies
   Fᵢⱼ(q(u)) ≥ 0.
2. If i ≤ l and r ≤ j, then Fᵢⱼ(q(w)) ≤ 0 for every w ≥ t.

Both hold initially at edge 0r and time zero. For example, on moving
from lr to lb, a newly interleaving chord has l < i < b < j ≤ r.
The signs from lb and br give Fᵢⱼ(pₗ) > 0 and Fᵢⱼ(pᵣ) ≥ 0, so the old
hit is a witness. A newly enclosing chord has i ≤ l < b ≤ j < r.
The signs from lr and br give nonpositive values at pₗ,pᵦ, hence at
the new hit. If i < l the first assertion supplies an earlier witness.
If i = l and b < j the old hit works directly. For i = l and j = b,
the new edge has zero moment at its hit and strictly negative slope.
For every other case with an earlier witness, an affine function which
goes from nonnegative to nonpositive stays nonpositive afterwards.
The step to br is proved separately.

At a side hit take m = l. At a vertex hit take m = r−1. In the latter
case the extra chords with l < i < r < j have Fᵢⱼ(pᵣ) < 0 by the edge
crossing sign, while j = r gives zero. The result is a boundary gap
and a point q(t) on its side, with 1 < k ≤ m < n and t > 0.

### 4. Apply equilibrium and isolate one strictly signed term

[StressBalance.lean](StressBalance.lean) proves `Equilibrium.cut` for
every subset S and every center q. Symmetry cancels the internal terms.

    ∑_{i∈S, j∉S} σᵢⱼ det(pᵢ−q,pⱼ−pᵢ)
      = ∑_{i∈S, j∉S} σᵢⱼ Fᵢⱼ(q) = 0.

Take S = {1,…,m}. The boundary terms 10 and m(m+1) vanish.
The chord signs handle j > m. For j = 0 the unweighted term is −tHᵢ,
nonpositive on the supported chords. In particular the term k0 equals
−σₖ₀ tHₖ < 0 because 0k is an internal triangulation edge. All terms
are nonpositive and one is strictly negative. This contradicts the
identity. The opposite choice of axes in the paper reverses these signs.

This proves `moments_across_a_cut`. It suffices that supported diagonals
have the stated incidences and nonnegative weights, with strict positivity
on the internal spokes of the chosen root. The result includes a flat
angle and a ray ending exactly at a vertex.

### 5. Control the full angle sum

[CyclicStress.lean](CyclicStress.lean), [BoundaryOrder.lean](BoundaryOrder.lean)
and [Reroot.lean](Reroot.lean) prove that one triangulation and one stress
table suffice at every corner. All spokes beyond the first, including
the other boundary side, now have strictly positive height.

[CornerFan.lean](CornerFan.lean) lists consecutive pairs of spokes.
Removing the last triangle removes exactly one summand.
[FanTrigonometry.lean](FanTrigonometry.lean), [AngleSum.lean](AngleSum.lean)
and [Lemma51.lean](Lemma51.lean) identify each sector by its dot product
and signed determinant, with a positive scale equal to the product of
ray lengths. The resulting Euclidean angle lies in (0,π). Suppose a
partial sum lies there too. Adding one sector gives a sum in (0,2π),
and the new spoke's strictly positive determinant makes its sine positive.
The sum must still lie in (0,π). Induction proves this for the entire
fan. Checking only the first and last directions could have missed a
full turn.

## Relation to the minimization argument

[RoutedStress.lean](RoutedStress.lean) describes an unordered piece ij
of a route uv by requiring distinct endpoints, no intervening corner and

    d(u,v) = d(u,i) + d(i,j) + d(j,v)

or the same equality with i,j exchanged. The intrinsic length d(i,j)
is the developed length on such a piece. The coefficient in the sum
τᵢⱼ is wᵤᵥ d(u,v)/d(i,j). The route ij itself contributes exactly wᵢⱼ
when clear, and all coefficients are nonnegative. The sum is zero on
unclear pairs. Subtracting an arbitrary η on boundary sides preserves
the diagonal law and symmetry.

[FirstVariation.lean](FirstVariation.lean) takes as hypothesis that the
linear form with these stress coefficients vanishes on every displacement.
The ordered sum counts each pair twice, giving the factor two in the
differential of squared length. Testing the two coordinate directions at
each vertex proves (5.3).

The [first-variation proof](Section53.md) derives this hypothesis
from a constrained local minimum on a realized triangular disk by
transporting the old walk. Constructing the minimizer remains separate.
See [the guide to Lemma 5.2](Section52.md) for the sign of the stress form and the variation. The general disk and extension theorems remain separate goals.

## Reproducing the checks

Use the [build instructions](README.md). [MomentAudit.lean](MomentAudit.lean)
prints the inputs and theorem signatures and checks 121 declarations,
including the real trigonometric instance. See `moment-audit-output.txt`.
The separate `audit-output.txt` retains the 269 earlier checks. The
combined total through Lemma 5.1 is 390. The project uses Lean and Mathlib 4.19.0.
