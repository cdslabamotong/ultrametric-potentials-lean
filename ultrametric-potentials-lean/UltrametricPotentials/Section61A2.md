# Draft 7, Section 6.1 · Closedness of the coordinate-map constraints

**Task A2 is verified in Lean 4.19.0.** A fixed triangulation and a fixed
set of directed boundary sides determine a closed set of placement–map
pairs. Together with [Task A1](Section61A1.md) this gives compactness of
the constrained pairs on the abstract faces. The last three modules give
an exact counterexample to closedness if the prescribed side set varies.

All names below are relative to `UltrametricPotentials.Moments.Flip`.

## Statement

Fix a pattern $T$ with corner occurrences $0,\ldots,n$. Write $S_T$ for
the union of its abstract faces. The placements $p$ vary in the compact
set $\mathcal A_T$ of normalized, weakly oriented presentations with
the prescribed lower bounds and side caps. The pseudodistance on $S_T$
is $\rho_p$. This formulation retains the same domain when a triangle
collapses or two points acquire zero distance.

Use a positive ultrametric $b$ on $q\ge 2$ labels, a possibly repeating
label map $\ell$, and the same probability simplex as in Draft 7. Set
$K=2/\sqrt3$. For fixed directed sides $J$, define $\mathcal C_{T,J}$
to be the pairs $(p,F)$ with $p\in\mathcal A_T$ and
$F:S_T\to\Delta_q$ satisfying

$$
\begin{aligned}
N_b(F(x)-F(y)) &\le K\,\rho_p(x,y) && (x,y\in S_T),\\
F(v_i)&=e_{\ell(i)} &&(0\le i\le n),\\
F((1-t)v_i+t v_j)&=(1-t)e_{\ell(i)}+t e_{\ell(j)}
  && ((i,j)\in J,\ 0\le t\le1).
\end{aligned}
$$

Here $v_i$ is an abstract corner. The edge parameter refers to the
abstract barycentric point, even when its developed image coincides with
other points. In the manuscript $J$ consists of the sides tight in the
input disk $X$. These include the closing side $(n,0)$ if it is tight.
The input and candidate triangulations may differ.

[`task_A2`](ClosedFields.lean) proves that $\mathcal C_{T,J}$ is closed
in the product of the full placement space and the space of all fields
with pointwise convergence. [`fieldPairs_compact`](ClosedFields.lean)
then proves its compactness.

## Proof

1. **Each distance inequality is closed.** For fixed $x,y$, evaluation
   at these points is continuous. The cut distance is a metric on the
   simplex by the earlier norm results. The function $p\mapsto\rho_p(x,y)$
   is continuous by `Collapse.disk_uniformContinuous`, including at
   degenerate placements. Comparing these two continuous functions by
   a weak inequality gives a closed set.
2. **Each trace equality is closed.** A fixed corner, or a fixed directed
   side and parameter, specifies one abstract point independently of $p$.
   Requiring its image to equal the prescribed vector is closed.
3. **Intersect the tests.** Arbitrary intersections preserve closedness,
   so every real parameter and every point pair are covered. Intersect
   with the inverse image of the closed placement set. Compactness now
   follows from the compact product proved in A1.
4. **Recover the scalar statement.** Reading the weights is continuous.
   The image of the compact pair set under this operation is exactly
   the pairs of placements and real arrays satisfying nonnegativity,
   normalization, corner and trace equalities, and every signed cut
   inequality. For the reverse inclusion, use the cut attaining the
   maximum for each point pair. This image is compact in a Hausdorff
   product and therefore closed.

[`task_A2_pointwise`](FieldLimits.lean) uses arbitrary nontrivial filters.
If placements converge and each scalar coordinate at each point converges,
then an eventual family of solutions has a solution as its limit. The
limiting array is allowed to be an arbitrary real array in the hypotheses.
Its nonnegativity and unit total mass follow in the conclusion. No claim
of sequential compactness of the entire uncountable product is needed.

## Why the input set of sides stays fixed

A side tight in $X$ has the same lower bound and upper cap. Thus it
remains tight for every admissible candidate. [`inputSides_tight`](InputTraces.lean)
also treats the cap on $(0,n)$ when the directed side is $(n,0)$.
An additional side may acquire equality only at the limiting placement.

**Verified example.** Consider the triangular placements
$(0,0),(1,0),(2,h)$ for $0\le h\le1$. Give the corners labels $1,0,1$
at unit label distance. Use the input at height one for the side caps.
When $h>0$, only $0\to1$ is tight. The side $1\to2$ has length
$\sqrt{1+h^2}$, which tends to one.

Let $z$ denote the horizontal coordinate of a developed point. It is
independent of $h$ at each fixed abstract point. Use the weights
$(1-r(z),r(z))$, where

$$
r(z)=\min\{1,\max\{1-z,\tfrac{11}{10}(z-1)\}\}.
$$

This field satisfies the required bound since $11/10\le 2/\sqrt3$
and horizontal displacement is bounded by intrinsic distance. It has
the prescribed affine trace on $0\to1$. At the midpoint of $1\to2$
the weight at label one is $11/20$ at every height. Affinity on that
newly tight side would require $1/2$.

Thus the same pairs belong to the moving-side set at every positive
height but their limit does not. [`TraceTest.moving_not_closed`](MovingTraceTest.lean)
proves the failure of closedness. [`TraceTest.fixed_limit`](MovingTraceTest.lean)
certifies that the limiting pair still satisfies the fixed constraints.
This example concerns the particular maps carried by the placements.
It makes no claim that the flat disk lacks a different solution.

## Lean entry points

| File | Contents |
|---|---|
| [FixedSideData.lean](FixedSideData.lean) | Abstract side points, `inputSides`, `AbstractCoordinates` and `fieldPairs` |
| [ClosedFields.lean](ClosedFields.lean) | Individual tests, `task_A2` and `fieldPairs_compact` |
| [FieldWeights.lean](FieldWeights.lean) | Real coordinates, equivalent signed cut tests and compact image |
| [FieldLimits.lean](FieldLimits.lean) | Pointwise limit theorems and equality at zero pseudodistance |
| [InputTraces.lean](InputTraces.lean) | Input caps, persistence of tightness and restriction of solutions from Section 5.2 |
| [TraceProfile.lean](TraceProfile.lean) | Explicit field, Lipschitz estimate, corner values and affine first side |
| [NewTightSide.lean](NewTightSide.lean) | Admissibility, changing tight set and midpoint calculation |
| [MovingTraceTest.lean](MovingTraceTest.lean) | Continuous path and counterexample to closedness for changing sides |

## Reproduction

After the build in [README.md](README.md), run `lake env lean FieldAudit.lean`.
The report `field-audit-output.txt` audits 44 theorems and 20 further
declarations. The following applications are compiled as a separate test.

```lean
import MovingTraceTest

open UltrametricPotentials UltrametricPotentials.Moments
open Flip Collapse Present Realize Vary Filter Topology

example {n q : ℕ} (X : Model n) (T : Pattern n) (D : LabelMetric q)
    (lab : Fin (n+1) → Fin q) :
    IsClosed (fieldPairs T D lab (inputCaps X) (inputSides X D lab)) ∧
    IsCompact (fieldPairs T D lab (inputCaps X) (inputSides X D lab)) :=
  ⟨task_A2 _ _ _ _ _, inputPairs_compact X T D lab⟩

example {n q : ℕ} {D : LabelMetric q} {T : Pattern n} {lab : Fin (n+1) → Fin q}
    {cap : Moments.Table} {J : Set (ℕ × ℕ)} {p : Config} {P : ℕ → Config}
    {φ : Point T.faces → Weights q} {U : ℕ → Point T.faces → Weights q}
    (hp : Tendsto P atTop (𝓝 p))
    (hu : ∀ x k, Tendsto (fun a => U a x k) atTop (𝓝 (φ x k)))
    (h : ∀ a, (P a, U a) ∈ weightPairs T D lab cap J)
    {x y : Point T.faces} (e : diskDist T.faces n p x y = 0) :
    φ x = φ y := by
  have ok := task_A2_pointwise (T:=T) (D:=D) (lab:=lab) (cap:=cap) (J:=J) hp hu
    (Eventually.of_forall h)
  exact ok.2.eq_of_zero e

example : ¬ IsClosed TraceTest.movingPairs := TraceTest.moving_not_closed
```

**Scope.** A2 proves equality on zero-distance classes. A3 will construct
the induced map on the quotient and verify its metric and boundary data.
A4 will relate these maps to the compact set of good squared-distance
vectors. The disk and plane extension theorems remain proposed.
