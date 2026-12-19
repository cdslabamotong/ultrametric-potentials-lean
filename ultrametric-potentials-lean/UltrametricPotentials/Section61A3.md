# Draft 7, Section 6.1 · Descent to the metric quotient

**Task A3 is verified in Lean 4.19.0.** Every admissible field on the
abstract faces induces a unique map on the intrinsic metric quotient
with that field as its pullback. This applies to a pointwise limit from
[Task A2](Section61A2.md), even when the limit has zero-area faces.
The same argument also yields **Task A4**, compactness of the set
$\mathcal B$ of good squared-distance vectors.

The names below are relative to `UltrametricPotentials.Moments.Flip`.
The links refer to files in the accompanying project archive.

## The result

Fix a triangulation $T$ with corner occurrences $0,\ldots,n$, a placement
$p$, and a positive ultrametric $b$ on $q\ge2$ labels. Labels may repeat
among the corners. Let $S_T$ be the union of the abstract faces, $\rho_p$
its intrinsic pseudodistance, and $\pi_p:S_T\to Z_p$ the quotient by
$\rho_p(x,y)=0$. Write $J$ for the directed sides prescribed at the input.
The closing side is indexed by $(n,0)$.

Let $F:S_T\to\Delta_q$ have the prescribed corner values and affine
traces on $J$, and suppose

$$
N_b(F(x)-F(y))\le \frac{2}{\sqrt3}\,\rho_p(x,y)
\quad\text{for all }x,y\in S_T.
$$

[`task_A3`](FieldDescent.lean) proves there is exactly one map
$G:Z_p\to\Delta_q$ with $G\circ\pi_p=F$. It satisfies

$$
\begin{aligned}
 N_b(G(z)-G(w)) &\le \frac{2}{\sqrt3}\,d_{Z_p}(z,w),\\
 G(\pi_p v_i)&=e_{\ell(i)},\\
 G(\pi_p((1-t)v_i+t v_j)) &=(1-t)e_{\ell(i)}+t e_{\ell(j)}
 \quad ((i,j)\in J,\ 0\le t\le1).
\end{aligned}
$$

Uniqueness refers to the specified field $F$. The corner and boundary
data alone need not determine an extension.

## What Lean checks

1. **Independence of representatives.** If $\rho_p(x,y)=0$, the cut
   distance of $F(x)$ and $F(y)$ is zero. Their difference has total
   mass zero, where the cut norm separates vectors. A2 therefore gives
   equality of the full vectors. `AbstractCoordinates.descend` uses
   `Quotient.lift` with this equality.
2. **The constant and every trace.** For any $z,w$, take representatives
   $x,y$. The quotient distance is exactly $\rho_p(x,y)$. Applying the
   inequality for $F$ proves the bound without changing its constant.
   Applying $G\circ\pi_p=F$ at the abstract corners and at each fixed edge
   parameter proves the prescribed data. Surjectivity proves uniqueness.
3. **One map for all signed cuts.** [`task_A3_weights`](QuotientWeights.lean)
   works with real coordinates. It gives nonnegative weights summing to
   one, all corner and boundary equations, and every signed-cut inequality
   for this single map. `QuotientWeights.bound` recovers the full norm
   estimate. `QuotientWeights.continuous` gives continuity of the weight
   vector. On the input disk with its own prescribed side set,
   `coordinateMap_iff_quotientWeights` recovers `CoordinateMap`.
4. **Varying domains.** [`task_A3_limit`](LimitDescent.lean) combines A2
   with descent. Its limit array consists initially of arbitrary real
   numbers. `task_A3_varying` starts with maps $G_a$ on $Z_{p_a}$ and
   assumes $p_a\to p$ and convergence of each
   $G_a(\pi_{p_a}x)_k$ along a nontrivial filter. It gives a unique
   quotient map realizing all these scalar limits. These are conditional
   limit statements. They assume the stated convergence.
5. **Identifications.** [`QuotientWeights.same_label`](CollapsedSides.lean)
   proves that two corners identified in the quotient must have the same
   label. `collapsed_rim_project` and `QuotientWeights.collapsed_rim`
   handle every parameter of a side of length zero, including $(n,0)$.
   Its affine formula is automatic even if the side is absent from $J$.

## A check at an actual collapse

[`DescentTest.lean`](DescentTest.lean) uses the A2 triangle with vertices
$(0,0),(1,0),(2,h)$ and labels $1,0,1$. At $h=0$ the second corner and the
midpoint of the closing side are distinct abstract points. Lean proves
that they have the same quotient image and that its value is $e_0$.
`TraceTest.height_limit` applies the varying-domain theorem as $h\downarrow0$.

The input at $h=1$ prescribes just $(0,1)$. The side $(1,2)$ becomes
tight at $h=0$. At its midpoint the descended weight at label $1$ is
$11/20$, while affine interpolation gives $1/2$. This particular map
fails the extra trace. The example leaves open whether another map
could meet it. The proof retains the input set $J$ throughout.

## Compactness corollary for Section 6.1

[`GoodFamily.lean`](GoodFamily.lean) defines goodness by the existence
of actual quotient weights satisfying the fixed traces. Pullback and
descent prove, for the admissible normalized placements of a fixed pattern,

$$
 \{p : (T,p)\text{ is admissible and good}\}
  = \operatorname{pr}_1(\mathcal C_{T,J}),
$$

where $\mathcal C_{T,J}$ is A2's compact set of placement–field pairs.
The projection is continuous. Taking the finite union over patterns
gives `goodFamily_compact`. The continuous map
$Z\mapsto(d_Z(i,j)^2)_{i<j}$ then gives
[`task_A4`](GoodFamily.lean), namely that $\mathcal B$ is compact for
the given input caps and $J$.

This proof uses the pointwise product topology from A1 and A2. It
bypasses the Arzelà–Ascoli step in Draft 7. It does not establish
uniform subsequence convergence. Compactness alone allows $\mathcal B$
to be empty. The good-minimizer argument, the domination by convex
combinations, and the general extension theorems require further work.

## Reproduction

Follow the build instructions in [README.md](README.md) and run
`lake env lean DescentAudit.lean`. The [audit](DescentAudit.lean) checks
59 new declarations, including 46 theorems. Its output is stored in
`descent-audit-output.txt`. The examples below also compile as one file.

```lean
import DescentTest
import GoodFamily

open UltrametricPotentials UltrametricPotentials.Moments
open Flip Collapse Present Realize Vary

example {n q : ℕ} {T : Pattern n} {D : LabelMetric q}
    {lab : Fin (n+1) → Fin q} {p : Config} {J : Set (ℕ × ℕ)}
    {F : FaceField T D} (h : AbstractCoordinates T D lab J p F) :
    ∃! G, QuotientCoordinates T D lab J p G ∧
      ∀ x, G (T.boundary.project p x) = F x :=
  task_A3 h

example {n q : ℕ} {T : Pattern n} {D : LabelMetric q}
    {lab : Fin (n+1) → Fin q} {p : Config} {J : Set (ℕ × ℕ)}
    {φ : Point T.faces → Weights q} (h : FaceWeights T D lab J p φ)
    (z w : T.boundary.Space p) :
    cutNorm D.table (h.descend z - h.descend w) ≤ diskK * dist z w :=
  h.descends.bound z w

example : TraceTest.secondCorner ≠ TraceTest.closingMid ∧
    TraceTest.pattern.boundary.project (FlatLimit.u 0) TraceTest.secondCorner =
    TraceTest.pattern.boundary.project (FlatLimit.u 0) TraceTest.closingMid :=
  ⟨TraceTest.different_points, TraceTest.same_projection⟩

example {n q : ℕ} (X : Model n) (D : LabelMetric q) (lab : Fin (n+1) → Fin q) :
    IsCompact (goodSquares X D lab) :=
  task_A4 X D lab
```
