# Ultrametric potentials in Lean 4

## Draft 22 · The square mixture

**Release 0.32.0** contains 367 library modules. The [build instructions](../README.md)
describe the checks, the source manifest and the scope of the archived run.
The [kernel replay](verification/kernel-replay.txt) checked 6,364 distinct constants.

* [SquareMixture.lean](SquareMixture.lean) defines the two pullbacks.
* [SquareEstimate.lean](SquareEstimate.lean) bounds their average.
* [SquareExtension.lean](SquareExtension.lean) handles traces, projection and attainment.
* [SquareExact.lean](SquareExact.lean) proves Proposition 6.2, the implication
  from an arbitrary admissible field bound to a network bound, and Corollary 7.2.

The manuscript describes the correspondence on pages 42–56.
See [CheckVerification.lean](../CheckVerification.lean) for the extended audit.

## Guide to earlier releases

Historical section references and counts below describe the named releases.
The replay file and build commands in the parent directory cover Draft 22.

## Draft 21 · Finite Wasserstein transport

**Release 0.30.0** includes the finite transport metric and the strict
comparison in Section 2.1. The [transport guide](Transport.md) connects
the paper to the formal statements. [TransportGap.lean](TransportGap.lean)
gives the exact gap and the values at one half.
[TransportObstruction.lean](TransportObstruction.lean) proves both bounds
in Proposition 2.4. The names are relative to
`UltrametricPotentials.Transport`.

The [verification log](verification/lean-check.txt) records a successful
kernel replay of 6,050 distinct constants across 346 modules. After
building the library, run `lake env bash verification/check.sh` to recompile
the ten polygon modules, the trace obstruction and eight transport
modules with warnings treated as errors, audit the transport results
and replay the library. See the parent README.md for the other checks.

## Planar polygon comparison

**Release 0.29.0** introduced the intrinsic geometry of closed planar polygonal
disks and the two applications to Wolenski’s questions. The
[polygon guide](Wolenski.md) gives the scope and assumptions. See
[Wolenski.lean](Wolenski.lean) for the map theorem and the three-point
statements. The declaration names are relative to
`UltrametricPotentials.Wolenski`.

## The planar Steiner ratio

[SectionSeven.lean](SectionSeven.lean) proves the planar inequality and the
exact minimum ratio $\sqrt{3}/2$. The equilateral triangle attains it.

Start with [the guide](Section7.md) and [the short check](Check7.lean).
The last statement in [SectionSeven.lean](SectionSeven.lean),
`UltrametricPotentials.Network.explicit_bound`, spells out the geometric
claim using standard types, with no project definitions in its statement.
The proof invokes the previously checked Theorem 1.1 through the contact
estimate in [NetPlane.lean](NetPlane.lean).

The 28 earlier axiom reports cover 2,546 distinct
declarations. The [Section 7 report](network-audit-output.txt) and
[kernel replay](verification/kernel-replay.txt) are included.
After `lake update` and `lake build`, run
`lake env bash verification/check_section7.sh` to reproduce these reports.
The earlier release notes below describe the status at their respective dates.

## Theorem 1.1 · Simultaneous Lipschitz extension

**Lean verifies the complete Theorem 1.1 for all finite injective placements
of at least two sites.** The [proof](Theorem11Proof.lean) has the type
[specified in the original project](Theorem11.lean). One continuous
probability map gives every eligible trace and all cut bounds at once.
Section 7 now uses this result to prove the network inequalities.

Read the [proof guide](Section64E7.md) or run this check after building
the project with Lean 4.19.0 and the matching Mathlib version.

```lean
import Theorem11Proof
open UltrametricPotentials
example : Theorem11 := theorem11
#print axioms UltrametricPotentials.theorem11
```

## Draft 8, Section 6.4 · Task E7

The [collinear construction](LineExtension.lean) gives the sharper
constant one, with equality for a suitable cut on each gap.
[Theorem11Proof.lean](Theorem11Proof.lean) combines this with the
E6 equivalence and gives an expanded statement in ordinary distances.
See the [examples](LineChecks.lean) and the [axiom report](line-audit-output.txt).

Version 0.27.0 contains 308 source modules and 27 audit reports covering
2,385 distinct declarations. [LineAudit.lean](LineAudit.lean) covers 47
new declarations. The [kernel replay](verification/kernel-replay.txt)
passed.

<details>
<summary>Earlier releases and historical verification status</summary>

The notes below record what was proved at each earlier release.
The E7 summary above supersedes their statements about work still open.

## Draft 8, Section 6.4 · Nearest-point projection and the plane

**Task E6 is verified.** [The nearest-point projection](HullProjection.lean)
exists for every nonempty finite family of sites, fixes the convex hull
pointwise and never increases Euclidean distances. The
[plane theorem](ProjectionExtension.lean) now proves the exact
`IsExtension` conclusion for every injective placement containing a
noncollinear triple. In particular, one set of probability coordinates
handles every cut and every eligible segment on the full plane.

The equivalence `Hull.theorem11_iff_collinear_hull` isolates the remaining
case of Theorem 1.1. It suffices to construct coordinates on the hull for
collinear sites. See the [proof guide](Section64E6.md) and
[examples](ProjectionChecks.lean).

Version 0.26.0 includes 301 source modules and 26 reports covering
2,338 distinct audited declarations. [ProjectionAudit.lean](ProjectionAudit.lean)
checks 49 new declarations. See the [audit](projection-audit-output.txt)
and [kernel replay log](verification/kernel-replay.txt).

## Draft 8, Section 6.4 · Gluing on the convex hull

**Task E5 is verified.** Given distinct sites containing a noncollinear
triple, [the main result](HullGluing.lean) gives a continuous probability
map on the closed convex hull with simultaneous traces on all eligible
segments. Every cut satisfies the bound $2/\sqrt{3}$ in Euclidean distance.

For any fixed choice of valid disk maps, the glued map on the hull is
unique. The proof checks [agreement at all contacts](HullAgreement.lean)
and [the bound on every segment](HullSegments.lean). See the
[proof guide](Section64E5.md) and [geometric checks](HullChecks.lean).

The [transfer lemma](HullTransfer.lean) takes a nonexpanding retraction
as a hypothesis. Task E6 above provides this retraction. The collinear
hull case remains open in the project.

Version 0.25.0 includes 296 source modules and 25 reports covering
2,289 distinct audited declarations. [HullAudit.lean](HullAudit.lean)
checks 69 new declarations. See the [audit](hull-audit-output.txt)
and [kernel replay log](verification/kernel-replay.txt).

## Draft 8, Section 6.4 · From triangle trees to polygonal disks

**Task E4 is verified.** [The main theorem](TreeAssembly.lean) gives
each component of the retained dual forest a positive numbered polygonal
disk. A tree of $m$ faces gives $m+2$ corner occurrences. The proof
establishes the [exact side correspondence](TreeCorrespondence.lean)
and [corner identifications](TreeCorners.lean), even with repeated
labels. Each such disk has a probability map with all eligible traces
and the intrinsic bound $2/\sqrt{3}$.

The [proof guide](Section64E4.md) includes checked examples. See also
the [tests](TreeChecks.lean). Task E5 above verifies agreement of
these maps on the intersections of the planar triangles. The full
plane theorem remains open in this project.

Version 0.24.0 includes 286 source modules and 24 reports covering
2,220 distinct audited declarations. [TreeAudit.lean](TreeAudit.lean)
checks 101 new declarations. See the [audit](tree-audit-output.txt)
and [kernel replay log](verification/kernel-replay.txt).

## Draft 8, Section 6.4 · The dual forest lemma

**Task E3 is verified.** [The main theorem](DualForest.lean) proves
that retaining precisely the adjacencies across ineligible interior
edges gives an acyclic Mathlib simple graph. Every component is a tree.
The combined theorem `Dual.plane_forest` starts with distinct sites
containing a noncollinear triple and supplies the data from E1–E3.

The proof uses [a potential on the sites](DualPotential.lean) and
[signed crossing counts](DualCurrent.lean). See the [proof guide](Section64E3.md)
and [concrete tests](DualChecks.lean). Task E4 above verifies the assembly
of the triangle trees into abstract disks. The plane extension theorem
remains open in this project.

Version 0.23.0 includes 275 source modules and 23 reports covering
2,119 distinct audited declarations. [DualAudit.lean](DualAudit.lean)
checks 78 new declarations. See the [audit](dual-audit-output.txt)
and [kernel replay log](verification/kernel-replay.txt).

## Draft 8, Section 6.4 · A triangulation preserving all eligible edges

**Task E2 is verified.** For distinct sites containing a noncollinear
triple, [the main theorem](PlaneTriangulation.lean) gives a finite
straight-line triangulation of the convex hull with every site as a
vertex. The same triangulation contains every eligible pair, including
ties, and every consecutive gap on a supporting line. The proof changes
only auxiliary heights and recovers empty open circumdisks for the
original sites. It establishes exact intersections even for subfaces
and unique incidence on each occupied side of a directed edge.

See the [proof and examples](Section64E2.md) and [regression
theorems](PlaneChecks.lean). Task E3 above gives the dual forest
argument in Section 6.4. The full plane theorem remains open here.

Version 0.22.0 includes 267 source modules and 22 reports covering
2,041 distinct audited declarations. [PlaneAudit.lean](PlaneAudit.lean)
checks the 88 new declarations. See the [audit](plane-audit-output.txt)
and [kernel replay log](verification/kernel-replay.txt).

## Draft 8, Section 6.4 · All eligible edges

**Task E1 is verified.** [The main theorem](EligibleEmbedding.lean)
establishes connectivity, empty closed diameter disks and the exact
intersection of every two distinct eligible edges. The relation is
the original `Eligible` in [Theorem11.lean](Theorem11.lean).
[The cut argument](EligibleConnectivity.lean) preserves all threshold
components, including ties. [Empty circles](EligibleCells.lean) give
a conditional result for the next step. Every cover by triangles
with empty open circumdisks contains all eligible edges as sides.
Task E2 above now supplies such a triangulation.

See the [proof guide](Section64E1.md) for hypotheses, examples and scope.
Version 0.21.0 includes 256 source modules and 21 reports covering
1,953 distinct declarations. [EligibleAudit.lean](EligibleAudit.lean)
checks 63 new declarations. The reports are `eligible-audit-output.txt`
and [the kernel replay log](verification/kernel-replay.txt).

## Draft 7, Section 6.2 · The weighted CAT(0) product

**Task D is verified.** The [weighted product](WeightedCAT.lean)
uses the [actual quotient disks](QuotientCAT.lean), including fully
collapsed factors. [The extension](ProductSides.lean) preserves the
parameter in every factor on each original tight side.

The [pullback](ProductPullback.lean) and [strong induction](DiskInduction.lean)
give `Moments.Flip.disk_coordinates` for all admissible weakly oriented
numbered presentations. This theorem requires no smaller-disk
hypothesis. It supplies one continuous probability map with the
$2/\sqrt3$ cut-norm bound and the prescribed affine side traces.
The plane extension in Theorem 1.1 remains open here.

See [Section62D.md](Section62D.md) for the precise hypotheses, proof
and examples. Version 0.20.0 contains 250 source modules and twenty
audit reports covering 1,890 distinct declarations. [ProductAudit.lean](ProductAudit.lean)
checks 94 new declarations. Its report is `product-audit-output.txt`.
After building, `lake env bash verification/replay.sh` runs a supplementary
[Lean kernel check](verification/ReplayProject.lean) on the project modules.

## Draft 7, Section 6.1 · Convex separation and simultaneous domination

**Task C is verified under the smaller-disk induction hypothesis.**
One finite family of good disks, with positive weights summing to one,
satisfies the squared-distance inequality for every pair of corners.
For $N$ corner occurrences the family needs at most $1+N(N-3)/2$ disks.
The proof uses a nonnegative separating vector and applies Carathéodory's
theorem to just the diagonal coordinates. The side caps supply the
remaining inequalities.

[Section61C.md](Section61C.md) gives the statement, proof and examples.
See [separation](OrthantSeparation.lean), [the main theorem](DiskAverages.lean)
and [the family with chosen coordinate maps](AverageMaps.lean). The
weighted corner-distance formula is nonexpanding and exact on prescribed
sides. The [product and extension](Section62D.md) use these bounds.

Version 0.19.0 contains 240 source modules and nineteen audit reports
covering 1,796 distinct declarations. [AverageAudit.lean](AverageAudit.lean)
checks 63 new declarations. Its report is `average-audit-output.txt`.

## Draft 7, Section 6.1 · Existence of a good minimizer

**Task B is verified under the induction hypothesis for shorter lists.**
Every selected minimum for strictly positive pair weights admits a map
on its intrinsic quotient with the required traces. In a same-size
reduction the proof recovers the original occurrence order and preserves
the objective and tie-break. Smaller pieces use only the stated induction
hypothesis. The three-corner case is unconditional.

Compactness from A4 extends the existence result to nonnegative weights.
For convex separation and the resulting average see [Task C](Section61C.md).

See the [proof guide and examples](Section61B.md), [main theorem](GoodMinimum.lean),
[vector formulation](PositiveCoefficients.lean) and [nonnegative case](NonnegativeCoefficients.lean).
The [folded triangle](MinimumChecks.lean) and [equilateral triangle](EquilateralMinimum.lean)
check both types of selected minima.

Version 0.18.0 contains 232 source modules and eighteen audit reports
covering 1,733 distinct declarations. [GoodMinimumAudit.lean](GoodMinimumAudit.lean)
checks 54 new declarations. Its report is `good-minimum-audit-output.txt`.

## Draft 7, Section 6.1 · Metric quotient and compactness

**Task A3 is verified.** The limiting probability field factors uniquely
through the metric quotient with its cut-norm bound, all corner values
and the traces prescribed by the input disk. The varying-domain version
works with coordinatewise limits along arbitrary nontrivial filters.

**Task A4 follows by projection.** For each triangulation, the good
placements are exactly the projection of A2's compact set of pairs.
A finite union over triangulations and the continuous squared-distance
map prove compactness of $\mathcal B$. For existence of a good minimizer
see [Task B](Section61B.md).

See the [proof guide and examples](Section61A3.md), [descent](FieldDescent.lean),
[real coordinates](QuotientWeights.lean), [limit theorems](LimitDescent.lean),
[zero-length sides](CollapsedSides.lean), [flattening test](DescentTest.lean)
and [compactness proof](GoodFamily.lean).

Version 0.17.0 contains 223 source modules and seventeen audit reports
covering 1,679 distinct declarations. [DescentAudit.lean](DescentAudit.lean)
checks 59 new declarations. Its report is `descent-audit-output.txt`.

## Draft 7, Section 6.1 · Closedness under pointwise convergence

**Task A2 is verified.** On a fixed abstract triangulation, the pairs
of admissible placements and fields satisfying all map constraints
form a closed, compact set. The pointwise theorem also handles limits
given only as arrays of real numbers. The prescribed sides are fixed
from the input disk. A flattening triangle proves that recomputing the
tight sides at each placement can destroy closedness of the pair set.

See the [proof guide](Section61A2.md), [main theorem](ClosedFields.lean),
[pointwise version](FieldLimits.lean) and [counterexample](MovingTraceTest.lean).
For descent and compactness of the squared-distance vectors see
[Tasks A3 and A4](Section61A3.md). Theorems 3.1 and 1.1 remain proposed.

Version 0.16.0 contains 217 source modules and sixteen audit reports
covering 1,620 distinct declarations. [FieldAudit.lean](FieldAudit.lean)
checks all 64 new declarations. Its report is `field-audit-output.txt`.

## Draft 7, Section 6.1 · Compactness of the probability simplex

**Task A1 is verified.** The coordinate simplex is homeomorphic to the
probability simplex equipped with the metric from the cut norm. Lean
therefore supplies a `CompactSpace` instance for the same `MassVector`
used in Section 5.2. The product of the fixed placement set with all
pointwise maps on the abstract faces is compact, including when the
domain has infinitely many points.

See the [proof guide](Section61A1.md), [cut convergence](SimplexConvergence.lean),
[compactness theorem](SimplexCompact.lean) and [product application](SimplexProducts.lean).
For closedness of the constraints see [Task A2](Section61A2.md).

Version 0.15.0 contains 209 source modules and fifteen audit reports
covering 1,556 distinct declarations. [SimplexAudit.lean](SimplexAudit.lean)
checks all 23 new declarations. Its report is `simplex-audit-output.txt`.

## Draft 6, Section 5.2 · Gluing the two solutions

**Task C3 is verified.** For two given admissible child maps, the prescribed
closing traces agree all along the common edge. The resulting parent map
has exactly the two given restrictions, the same Lipschitz bound and all
required outer traces. The [coordinate theorem](CoordinateGluing.lean)
specializes this to the cut norm with constant $2/\sqrt{3}$. The [transfer
theorem](InsertionGluing.lean) returns a solution to the pre-insertion
disk with identical outer boundary data.

Read the [proof guide](Section52C3.md), [fixed-map theorem](GlueDivision.lean),
[positive minimizer case](SelectedCoordinates.lean) and
[nonconstant example](PastingChecks.lean). The general existence
argument still requires the smaller-disk induction hypothesis. Theorems
3.1 and 1.1 remain unproved in this project.

Version 0.14.0 contains 206 source modules and fourteen audit reports
covering 1,533 distinct declarations. [PastingAudit.lean](PastingAudit.lean)
checks all 63 new theorems. Its report is `pasting-audit-output.txt`.

## Draft 6, Section 5.2 · Admissibility of both pieces

**Task C2 is verified.** Both pieces inherit the lower bounds and the
common edge stays tight. Each inclusion preserves the intrinsic distance
between every pair of points. For points on opposite sides the parent
distance is the minimum of the two child distances summed at a shared
edge point, with one local parameter reversed.

Start with the [guide](Section52C2.md), [main comparison](TightDivision.lean),
[application to selection](SelectedDivision.lean),
[induction inputs](InductionBounds.lean) and [tests](AdmissibilityChecks.lean).
The [crossing formula](SeamDistance.lean) is used in [Task C3](Section52C3.md).
Theorems 3.1 and 1.1 remain proposed.

Version 0.13.0 contains 192 source modules and thirteen audit reports
covering 1,470 distinct declarations. [AdmissibleAudit.lean](AdmissibleAudit.lean)
checks all 81 new theorems. See `admissible-audit-output.txt` for the report.

## Draft 6, Section 5.2 · Division along an inserted diagonal

**Task C1 is verified.** An internal edge of any positive numbered disk
splits the disk into two smaller positive triangulations. The proof checks
the exact corner counts, cyclic order, arbitrary labels, directed sides
and the disjoint partition of the faces. The two closed images meet
precisely along the common edge, with opposite local parameters.

Start with the [proof guide](Section52C1.md), [main theorem](SplitDiagonal.lean),
[material embeddings](SplitRegions.lean) and [examples](SplitExamples.lean).
The [metric comparison](Section52C2.md) now supplies the lower bounds
and tight closing side in both smaller disks.

Version 0.12.0 contains 182 source modules and twelve audit reports covering
1,389 distinct declarations. [SplitAudit.lean](SplitAudit.lean) checks all
81 new theorems. See `split-audit-output.txt` for the report.

## Draft 5, Section 5.2 · Visible diagonal insertion

**Every missing visible diagonal admits a strictly improving flip.
A finite sequence of permitted moves inserts the diagonal.** The
[Task B guide](Section52B.md) covers the [geometric bend](VisibleBend.lean),
[recursive flip](VisibleFlip.lean), [insertion theorem](InsertVisible.lean)
and a [pentagon with a flat maximum](BendPentagon.lean).
The [division theorem](Section52C1.md) now applies directly to this insertion.
The full extension theorem is still open in this project.

Version 0.11.0 includes 173 source modules and eleven audit files covering
1,308 distinct declarations. [BendAudit.lean](BendAudit.lean) checks the
79 new theorems. The report is in `bend-audit-output.txt`.

## Draft 5, Section 5.2 · Local diagonal flip

**A strict downward bend in the interpolated absolute height gives a
convex flip that preserves all intrinsic distances and decreases the
potential.** Read the [proof guide](Section52Flip.md) and the
[three main theorems](FlipCriterion.lean). The
[exact examples](FlipExamples.lean) show why crossing alone is insufficient.
[Finite descent](FlipDescent.lean) excludes infinite strictly decreasing
chains. The [Task B proof](Section52B.md) supplies the required bend.

Version 0.10.0 included 162 source modules and ten audit files covering
1,229 distinct declarations. [FlipAudit.lean](FlipAudit.lean) checks
71 new theorems. See `flip-audit-output.txt` for the report.

## Draft 4, Sections 5.1–5.2 · Positive realization

**Every positive abstract presentation gives an indexed intrinsic disk
on the original metric quotient.** See the [proof guide](PositiveRealization.md),
[main theorem](PositiveRealization.lean), [homeomorphism](MaterialTopology.lean)
and [overlapping example](OverlapCheck.lean). The [selected minimum
theorems](PositiveMinimum.lean) now construct the geometric model directly.
For a positive selected minimum, at least four corners and positive
pair weights give a tight diagonal. With symmetric ultrametric bounds its
open geodesic avoids the whole boundary.

Version 0.9.0 included 153 source modules and nine audit files covering
1,158 distinct declarations. [RealizationAudit.lean](RealizationAudit.lean)
checks 108 new theorems. See `realization-audit-output.txt` for the report.

## Draft 4, Section 5.1 · Degenerate faces

**The positive cases imply the degenerate cases with the same Lipschitz
constant and every tight boundary trace.** Read the [proof guide](Section51C.md)
and [main theorem](DiskReduction.lean). Lean checks the [walk comparison](PatchMetric.lean),
[termination](ReductionStop.lean), [zero edges](ZeroEdges.lean) and
[boundary split](CollapsedFaces.lean). The positive existence theorem
remains a hypothesis.

Version 0.8.0 included 140 source modules and eight audit files covering
1,050 distinct declarations. [ReductionAudit.lean](ReductionAudit.lean)
checks 170 new theorems. See `reduction-audit-output.txt` for the report.

## Draft 4, Sections 5.1–5.2 · Compactness and selection

**The normalized feasible family is compact. Every nonempty family has
a selected minimizer.** Start with the [proof guide](Section51B.md),
[compactness](CompactPresentations.lean) and [selection](SelectedMinimum.lean).
The [triangle example](FlatLimit.lean) shows why the admissible family
must allow degenerate faces. For any matching positive indexed realization,
[the comparison theorem](RealizedSelection.lean) now supplies the local
and fan comparisons used in the proof of an active diagonal.

Version 0.7.0 included 118 source modules and seven audit files covering
880 distinct declarations. [CompactnessAudit.lean](CompactnessAudit.lean)
checks 96 new theorems. See `compactness-audit-output.txt` for the report.

## Draft 4, Section 5.1 · Uniform stability under degeneration

**Moving each vertex by at most ε changes every intrinsic distance by
at most 2Fε, where F is the number of faces.** This includes triangles
collapsed to segments or points. See the [proof guide](Section51.md),
the [main estimate](AbstractFaces.lean), the [metric quotient](CollapsedMetric.lean)
and the [uniform limit](UniformDegeneration.lean). The
[two-face example](SharpCollapse.lean) attains equality.

[DegenerationAudit.lean](DegenerationAudit.lean) prints the assumptions,
theorem statements and axiom dependencies. The 81 new checks appear in
`degeneration-audit-output.txt`. Version 0.6.1 contained 106 source modules
and six audit files covering 784 declarations. Earlier guides retain the
section and page references from their original drafts.

## Draft 3, Sections 5.2–5.3 · First variation and equilibrium

**A local minimum gives equilibrium.** For a positive indexed triangulation
with all diagonal bounds strict, Lean derives stationarity, the multiplier
sign, equilibrium, the visibility law and tightness of all boundary sides.
At four or more corners, the additional minimum comparison and tie-break
against fans force an active diagonal. With ultrametric bounds its open
geodesic avoids the boundary.

Read the [proof guide](Section53.md) for the exact hypotheses and two
checked examples. [MinimumEquilibrium.lean](MinimumEquilibrium.lean) gives
the entry points. [VariationAudit.lean](VariationAudit.lean) prints their
types and the dependencies of all 140 new theorems. The proof uses the
old geodesic as a walk transported by barycentric interpolation, so its
crossing sequence need not persist as a shortest path.

The reports through this part cover 703 declarations. See
`variation-audit-output.txt` for the first-variation checks.

## Draft 3, Section 5.4 · Shortening diagonal 02

**A continuous perturbation exists in the strict diagonal case.** For
every sufficiently small positive decrease of the squared length of 02,
Lean constructs a positive fan with fixed side lengths and fixed remaining
spokes. The intrinsic bounds and strict convexity persist. Start with
[the proof guide](Section54.md), [the construction](FanCompetitor.lean)
and [the comparison at the minimum](MinimumContradiction.lean).

The comparison proves that a selected positive disk must have an active
diagonal if stationarity holds in the slack case. The new theorem
`Vary.selected_active` supplies this step using local minimality.
The 93 theorems of Section 5.4 appear in `perturbation-audit-output.txt`.

## Draft 3, Lemma 5.2 · Sign of the stress form

**The stress form is nonpositive for all real vertex data.** Start with
[the proof guide](Section52.md) and [the theorem](Lemma52.lean).
The proof covers either orientation of a strictly convex polygon.
[The link to Lemma 5.1](FanConvexity.lean) derives strict supporting sides
from an indexed disk with the visibility and equilibrium hypotheses.
[The energy comparison](RoutedVariation.lean) starts from stationarity.
[The square and rhombus](RhombusCheck.lean) show that even a shorter
diagonal can leave the energy unchanged.

The 80 theorems in this part appear in `stress-audit-output.txt`.

## Draft 3, Lemma 5.1 · Moments across a cut

**Every corner angle is strictly less than π under the equilibrium and
visibility hypotheses.** The [proof guide](Section5.md) explains the inputs
and the finite proof for overlapping developments. See [the main Lean
theorem](Lemma51.lean), [the visibility equivalence](VisibleChord.lean) and
[the cut identity](StressBalance.lean). A second entry point starts from
positive route weights and the vanishing first variation.
[Sections 5.2–5.3](Section53.md) derive this stationarity condition.

The 121 checks for this part
are in `moment-audit-output.txt`, including the real radian instance.
The earlier 269 checks are in `audit-output.txt`.

## Section 4 of Draft 2

**The intrinsic extension lemma is proved for a metrically realized flat
mesh.** Start with the [proof guide](Section4.md), the
[polygonal metric and main theorem](PolygonMetric.lean) or the [mesh definition](DevelopedMesh.lean).
Lean derives the seam distance formula, source CAT(0) comparison and flat charts. The proof uses a
finite subdivision argument and common descent. The guide explains the
precise hypotheses and how the argument differs from Draft 2.
The compiler's axiom report in `audit-output.txt` covers Sections 2 through 4.

## Section 3 of Draft 2

**The tight triangle estimate and sharpness are proved.** Start with the
[proof guide](Section3.md) and [main theorem](TightTriangle.lean).
The same barycentric map works for every cut of the full label set.
The proof includes the exact gradient formula, a shorter scalar argument,
and an equilateral example that attains the constant. The intrinsic extension lemma is treated separately in Section 4.

## Section 2 of Draft 2

**Proposition 2.1 and Corollary 2.2 are proved.** Start with
[the proof guide](Section2.md), [the expanded formula](Equation21.lean)
or [the main proof](ClusterNorm.lean). The proof applies to all positive
finite ultrametrics with at least two labels. The archive includes the
compiler's axiom report in `audit-output.txt`.

</details>

## How to run it

Use Lean 4.19.0 with Lake and the matching Mathlib tag. The toolchain and dependency
versions are specified in this directory. With Elan and Git installed, run these
commands from the folder containing `lakefile.toml`.

```sh
lake update
lake build
lake env lean Audit.lean
lake env lean MomentAudit.lean
lake env lean StressAudit.lean
lake env lean PerturbationAudit.lean
lake env lean VariationAudit.lean
lake env lean DegenerationAudit.lean
lake env lean CompactnessAudit.lean
lake env lean ReductionAudit.lean
lake env lean RealizationAudit.lean
lake env lean FlipAudit.lean
lake env lean BendAudit.lean
lake env lean SplitAudit.lean
lake env lean AdmissibleAudit.lean
lake env lean PastingAudit.lean
lake env lean SimplexAudit.lean
lake env lean FieldAudit.lean
lake env lean DescentAudit.lean
lake env lean GoodMinimumAudit.lean
lake env lean AverageAudit.lean
lake env lean ProductAudit.lean
lake env lean EligibleAudit.lean
lake env lean PlaneAudit.lean
lake env lean DualAudit.lean
lake env lean TreeAudit.lean
lake env lean HullAudit.lean
lake env lean ProjectionAudit.lean
lake env lean -DwarningAsError=true LineAudit.lean
lake env lean -DwarningAsError=true NetworkAudit.lean
lake env bash verification/replay.sh
```

Lake may fetch Mathlib's precompiled files on the first run. In an environment
where the cache is unavailable, the following POSIX shell commands request a
source build. This can take significantly longer.

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake build
lake env lean Audit.lean
lake env lean MomentAudit.lean
lake env lean StressAudit.lean
lake env lean PerturbationAudit.lean
lake env lean VariationAudit.lean
lake env lean DegenerationAudit.lean
lake env lean CompactnessAudit.lean
lake env lean ReductionAudit.lean
lake env lean RealizationAudit.lean
lake env lean FlipAudit.lean
lake env lean BendAudit.lean
lake env lean SplitAudit.lean
lake env lean AdmissibleAudit.lean
lake env lean PastingAudit.lean
lake env lean SimplexAudit.lean
lake env lean FieldAudit.lean
lake env lean DescentAudit.lean
lake env lean GoodMinimumAudit.lean
lake env lean AverageAudit.lean
lake env lean ProductAudit.lean
lake env lean EligibleAudit.lean
lake env lean PlaneAudit.lean
lake env lean DualAudit.lean
lake env lean TreeAudit.lean
lake env lean HullAudit.lean
lake env lean ProjectionAudit.lean
lake env lean -DwarningAsError=true LineAudit.lean
lake env lean -DwarningAsError=true NetworkAudit.lean
lake env bash verification/replay.sh
```

## Reading the specification

Start at the end of `Theorem11.lean`. For each injective placement of at least
two sites, the conclusion asks for a bottleneck table `b` and a single field
of probability vectors `φ`. Follow the definitions upward.

- `Plane` is a pair of real numbers. `distSq` uses the sum of the squares of
  the coordinate differences. No ambient product norm enters the distance bound.
- `Reach p s i j` means there is a finite chain of site indices from i to j
  in which every step has squared Euclidean length at most s. The reflexive
  transitive closure allows a chain with no steps when i = j.
- `IsBottleneck` specifies the unique nonnegative b for which b(i,j)² is the
  least feasible nonnegative squared threshold. The table is required in the
  conclusion so the statement cannot hold just because a premise on b is empty.
- `Cut n` includes a finite set of indices and proofs that it and its complement
  are nonempty. `signed` takes the minimum ordinary bottleneck distance to the
  opposite side and multiplies it by +1/2 or -1/2.
- `IsExtension` requires coordinatewise continuity, nonnegative entries of sum
  one, the prescribed unit vectors at the sites, the entire affine vector on
  every eligible segment, and the bound on every cut potential. Coordinatewise
  continuity is equivalent to continuity into the finite-dimensional simplex.
- The projected potential uses the same φ at all points for every cut. The
  paper's inequality and the implemented inequality are equivalent because both
  sides of the absolute-value inequality are nonnegative.

```text
|F_D(x) − F_D(y)| ≤ (2/√3) ‖x − y‖₂
                 ⇔ 3 (F_D(x) − F_D(y))² ≤ 4 distSq(x,y).
```

## What the supporting lemmas establish

`Checks.lean` proves that the minimum squared threshold is attained at a squared
site distance. It also proves that any table meeting the specification is
unique, zero on the diagonal, symmetric and ultrametric, and is positive off
the diagonal for distinct sites. The eligibility test is equivalent to the
absence of a chain consisting entirely of strictly shorter steps.

`Comparison.lean` proves the numerical square-root fact from completeness
of the reals. It applies `exists_bottleneck_of_roots` to construct the ordinary
bottleneck distances. The theorem `exists_unique_bottleneck` has no hypothesis
on the placement. The lemmas `eligible_iff_length` and `cut_bound_iff` compare
the squared formulas with ordinary lengths. In the latter, r is any nonnegative
real with r² = 3. Its existence follows from `nonnegative_root` applied to 3.

The results `IsExtension.at_site_potential` and `IsExtension.segment_potential`
are conditional on a candidate extension. They verify that the vector requirements
give the scalar values in the paper. The equivalence `separate_goals` separates
the distance-table construction from the geometric existence problem.

`Audit.lean` prints the definitions and the axiom dependencies of the supporting
results. Successful compilation checks the formal statement and these lemmas.
The final result and its proof dependencies are printed by
`LineAudit.lean`. The theorem `theorem11_fixed` also works with an
arbitrary supplied table satisfying the bottleneck specification.

For a sanity check, think of a unit equilateral triangle. Each pair is
eligible because no chain of strictly shorter steps joins distinct vertices.
All three sides must be interpolated even though a single minimum spanning
tree contains only two. At the midpoint of the side joining i and j, the
required vector has coordinates 1/2 at i and j and 0 at the third vertex.
Every cut potential at that point uses those same three numbers.
