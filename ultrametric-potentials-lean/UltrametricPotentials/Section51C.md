# Draft 4, Section 5.1 · Reduction of degenerate presentations

**Lean proves the reduction to positive disks.** Fix an admissible presentation
with $N$ corner occurrences, allowing repeated labels and collapsed faces.
If the required maps exist for the positive admissible polygons in the
reduction with at most $N$ corners, they exist on the original metric
quotient with the same Lipschitz bound and all tight boundary traces.

The main declaration is [section_5_1_disk](DiskReduction.lean). It takes the
positive cases as a hypothesis. The proof of the implication handles both
segments and points internally. It does not assume minimality, generic
position, a lower bound on positive areas, or a termination principle for
flips.

## Exact statement and checks

The code uses indices $0,\ldots,n$, so $N=n+1$. The argument applies to a
metric target with a specified reversible constant-speed interpolation
operation. The parameter $k$ is the Lipschitz bound. The data $v_i$ are
prescribed target points. The symmetric table $u$ is ultrametric and
satisfies
$$
 d_Y(v_i,v_j) \le k u_{ij}, \qquad u_{ij} \le d_X(i,j).
$$
An instance for the manuscript would use probability vectors, the distance
induced by $N_b$, $k=2/\sqrt 3$, and affine interpolation. This file
abstracts over that choice.

```lean
import ReductionChecks
open UltrametricPotentials UltrametricPotentials.Moments
open UltrametricPotentials.Moments.Present
open UltrametricPotentials.Moments.Reduce
open UltrametricPotentials.Moments.Collapse

variable {Y : Type*} [MetricSpace Y] {n : ℕ} {T : Pattern n}
  {q : Vary.Config} {v : Fin (n+1) → Y} {u : Fin (n+1) → Fin (n+1) → ℝ} {k : ℝ}

example (J : Interpolation Y) (ok : Oriented T.faces q) (hk : 0 ≤ k)
    (lower : ∀ a b, u a b ≤ cornerDist T.faces n q a.val b.val)
    (symm : ∀ a b, u a b = u b a)
    (ultra : ∀ a b c, u a b ≤ max (u a c) (u c b))
    (span : ∀ a b, dist (v a) (v b) ≤ k * u a b)
    (positive : MetricCases n (place q) v u k J) :
    Solution T q v u k J :=
  section_5_1_disk J ok hk lower symm ultra span positive

example {α : Type} [Finite α] {p : α → Plane} {S : Disk α}
    (ok : Valid p S) :
    ∃ U, Route p S U ∧ Valid p U ∧ U.size = S.size ∧ Stop p U :=
  finite_reduction ok

example : Perturb.length Check.C Check.C = 0 ∧
    charge Check.A Check.B Check.C + charge Check.A Check.C Check.B -
      (charge Check.C Check.C Check.A + charge Check.C Check.B Check.C) = 8 :=
  Check.collapsed_diagonal
```

`MetricCases` quantifies over every smaller or equally sized positive
numbered presentation with positions and values drawn from the given
finite data, subject to its own intrinsic lower bounds. `Solution` is
one function on the zero-distance quotient, Lipschitz on all pairs,
with the required corner values and prescribed values at every parameter
on each tight side, including the closing side. Both predicates use
the same quotient as the [stability proof](Section51.md).

## Why the flip preserves distances

Write $C=(1-t)A+tB$ with $0<t<1$. The old patch consists of the triangle
$ABD$ and the collapsed face $ABC$ attached along its entire image $AB$.
The replacement is $ACD$ and $CBD$. Their union is $ABD$ and their
intersection is precisely $CD$, even when the union is a segment.

For $x$ in the first new triangle and $y$ in the second, let $s$ be the
weight of $A$ in a representation of $x$ and $r$ the weight of $B$ in
a representation of $y$. Choose $\lambda\in[0,1]$ satisfying
$$
 (1-\lambda)st=\lambda r(1-t).
$$
Expanding both barycentric formulas puts $(1-\lambda)x+\lambda y$ on
$CD$. This also works when both sides of the balance equation vanish.
Thus one straight step splits into two steps at exactly the same total
cost. Taking $x=y$ proves the intersection assertion.

[PatchMetric](PatchMetric.lean) verifies the walk equivalence in a common
material space. The patch has a map $j$ with $D(jz)=z$ on $ABD$.
All other cells and their developments are arbitrary. The equality of
walk costs holds for any two points, including interior points. This
statement explicitly requires the common patch parametrization.

[DiagonalReplacement](DiagonalReplacement.lean) gives a second proof
at the level needed for induction. It transfers short maps in both
directions for **arbitrary boundary trace conditions**. The proof works
directly on the two recursive triangulations. In particular, the final
disk theorem needs no supplied embedding of either patch. All outside
side parameters survive, even if unrelated parts of the disk have the
same planar image.

## Why the process terminates

The potential is the sum of the perimeters of all zero-area faces.

| Neighbor of $ABC$ across $AB$ | Decrease in potential |
| --- | --- |
| Positive $ABD$ | $2\lvert AB\rvert$ |
| Flat $ABD$ | $2(\lvert AB\rvert-\lvert CD\rvert)$ |

The [diameter argument](FlatDiameter.lean) puts $D$ in the closed segment
$AB$ in the flat case by maximality of $AB$ among edges of all degenerate
faces. Since $C$ is strictly internal, $\lvert CD\rvert<\lvert AB\rvert$.
The strict inequality still holds if $C=D$ or if $D$ is an endpoint.

A decrease in a real number alone would not rule out infinite descent.
[ReductionChain](ReductionChain.lean) proves finiteness of disks at fixed
size over a finite set of corner symbols and excludes an infinite chain
of strict drops. [ReductionStop](ReductionStop.lean) selects a reachable
minimum of the potential. Any flat face can be exposed by changing the
distinguished cut. A longest flat edge there would permit a further
strict drop unless a smaller-disk case is available. The theorem
`finite_reduction` returns a finite route and its terminal case.
[BoundaryOrderReduction](BoundaryOrderReduction.lean) verifies that the
cyclic order of all corner occurrences is preserved.

## The three reductions to smaller problems

* **Zero diagonal.** Each half obtains its own boundary copy of the
  zero-length edge. Both maps assign its sole point the same required
  value. Gluing them preserves the bound.
* **Zero boundary edge.** Delete the incident face and identify its
  two coincident sides at equal parameters. The two remaining arms form
  one disk with one fewer face. If both arms survive, use induction once
  on that whole disk. Two independently chosen maps could disagree along
  a slack common side. A bare arm contributes a side, and two bare arms
  leave just a segment or point.
* **Flat face with a longest boundary side.** The two arms meet at $C$.
  Since $u_{AB}\le\max(u_{AC},u_{CB})<\lvert AB\rvert$, the old boundary
  side does not require an affine trace. The two new traces agree at $C$
  and paste with the same Lipschitz constant.

See [ZeroEdges](ZeroEdges.lean), [CollapsedFaces](CollapsedFaces.lean)
and [ReductionBase](ReductionBase.lean). The induction parameter is the
number of faces. A numbered polygon with $N$ corners has $N-2$ faces.

## How admissibility passes to a piece

The original quotient itself is a useful target. Send each abstract
point to its zero-distance class. This is a short map on each face.
The reduction transports that map with its prescribed corner values.
On each smaller piece the transported map gives
$$
 u_{ij}\le d_X(i,j)\le d_{\mathrm{piece}}(i,j).
$$
This proves the lower bounds simultaneously. In the flip case both
directions are available. The original quotient attains the corner
bounds in [PatternReduction](PatternReduction.lean).

[ArmEncoding](ArmEncoding.lean), [ArmPasting](ArmPasting.lean) and
[ArmRestriction](ArmRestriction.lean) identify the chart formulation
with the original abstract triangulation. [QuotientMaps](QuotientMaps.lean)
proves the all-pairs estimate by testing finite walks and taking the
infimum, then descends through zero-distance classes. [RenumberDisk](RenumberDisk.lean)
puts the positive cases back into the original numbered format. No
assumption of injectivity of the planar development enters this argument.

## Checks and remaining work

[ReductionChecks](ReductionChecks.lean) verifies two exact decreases of 8,
a pentagon merging to a quadrilateral, and a useful failure case.
On a line with $A=0$, $B=4$, $C=2$, $D=9$, flipping the nonmaximal $AB$
increases the potential from 26 to 32. This explains the selection rule
in Draft 4. The rule in the draft is sufficient.

Run the [build instructions](README.md), followed by
`lake env lean ReductionAudit.lean`. The report
`reduction-audit-output.txt` lists all 170 new theorems. The eight
reports together cover 1,050 declarations.

The outstanding positive-disk existence theorem is the premise
`MetricCases`. [Positive realization](PositiveRealization.md) now constructs
the indexed geometry for every positive presentation. Cutting along an
arbitrary visible tight diagonal, averaging and the passage to the plane
remain open in this project. The formal
result here is the reduction in Section 5.1. It does not establish
Theorem 1.1 or the Gilbert–Pollak inequality.
