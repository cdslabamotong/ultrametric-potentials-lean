# Draft 4, Section 5.1 · Uniform stability under degeneration

**For a fixed family of $F$ abstract faces, moving every corner by at most
$\varepsilon$ changes every intrinsic distance by at most $2F\varepsilon$.**
The estimate allows either placement to contain faces that collapse to
segments or points. The two-face example below attains equality.

The main result is [section_5_1_bound](AbstractFaces.lean). The companion
[quotient_bound](CollapsedMetric.lean) compares the corresponding metric
quotients. Both use the namespace `UltrametricPotentials.Moments.Collapse`.

## Statements checked in Lean

The manuscript uses $n$ corners. In the code `n` denotes the last index,
so the active vertices are $0,\ldots,n$. A placement is an arbitrary
function from natural numbers to pairs of reals. Only this finite prefix
enters the formulas. The distance `length` in the hypothesis is the
Euclidean square root of the sum of squared coordinate differences.

```lean
import SharpCollapse
open UltrametricPotentials UltrametricPotentials.Moments
open UltrametricPotentials.Moments.Collapse
open Filter Topology

variable {K : Faces} {n : ℕ} {p q : Vary.Config}

example (H : Collapse.Boundary K n) (x y : Point K) :
    |diskDist K n p x y - diskDist K n q x y|
      ≤ 2*(K.card:ℝ)*maxMove n p q :=
  section_5_1_bound H p q x y

example (H : Collapse.Boundary K n) (x y : Point K) :
    |dist (H.project p x) (H.project p y) - dist (H.project q x) (H.project q y)|
      ≤ 2*(K.card:ℝ)*maxMove n p q :=
  H.quotient_bound p q x y

example (H : Collapse.Boundary K n) {P : ℕ → Vary.Config}
    (h : ∀ i ≤ n, Tendsto (fun j => P j i) atTop (𝓝 (p i))) :
    TendstoUniformly (fun j xy => diskDist K n (P j) xy.1 xy.2)
      (fun xy : Point K × Point K => diskDist K n p xy.1 xy.2) atTop :=
  disk_uniform_limit H h
```

## Domain and hypotheses

[AbstractFaces](AbstractFaces.lean) represents each abstract triangle by
the set of its three corner indices. An element of `Point K` is a vector
of nonnegative barycentric weights supported on one of the faces and
summing to one. A point on a common edge therefore has the same
representation in both faces. Unrelated points in overlapping developed
images keep their separate abstract identities.

The condition `Collapse.Boundary K n` requires $n>0$, all indices in
range, and a face containing each pair $i,i+1$ for $0\le i<n$. These
conditions give a walk between any two points via the boundary chain.
They hold for polygonal triangulations. The proof also permits larger
simplices and does not need the closing edge, a choice of orientation,
or any lower bound on the face areas.

For placement $p$ the developed point is $P_p(x)=\sum_i x_i p_i$.
Take the infimum of the sums of Euclidean lengths of finite walks in
which each step has its two endpoints in one common closed face. The
definition uses [Vary.travel](CellWalk.lean) from the equilibrium proof.
The theorem `same_face` identifies the distance in a face with the
Euclidean distance, including on collapsed faces.

The [metric quotient](CollapsedMetric.lean) identifies precisely the
pairs at zero walk distance. Let $\pi_p$ denote the projection. The
comparison concerns $d_p(\pi_p x,\pi_p y)$ and $d_q(\pi_q x,\pi_q y)$.
These are distances on two possibly different spaces. No identification
of their quotient classes is assumed.

## Proof

### 1. Shorten arbitrary walks

[ShortWalk](ShortWalk.lean) proves `compress`. Every finite walk admits
a replacement with the same endpoints, no greater cost and at most
$F$ steps. In the induction, let $S$ be the set of faces visited by a
prefix ending at $y$ of cost $L$. Keep two kinds of walks from the start.

* One reaches $y$ in at most $|S|$ steps of total cost at most $L$.
* For every point $z$ in any visited face, one reaches $z$ in at most
  $|S|$ steps of cost at most $L+|P_p(y)-P_p(z)|$.

An old face already has the shortcut for the next endpoint. Entering
a new face allows one more step, directly to any point of that face.
The Euclidean triangle inequality preserves the earlier estimates.
This argument also handles repeated visits and steps of zero cost.

### 2. Bound point displacement in Euclidean length

Put $u_i=p_i-q_i$ and $\varepsilon=\max_i |u_i|$. For a scalar sequence
$f_i$ and its weighted mean $\mu$, expanding
$\sum_i x_i(f_i-\mu)^2\ge0$ gives $\mu^2\le\sum_i x_i f_i^2$.
[VertexDisplacement](VertexDisplacement.lean) applies this to the two
components of $u_i$ and adds the inequalities before taking a square root.

$$
 |P_p(x)-P_q(x)|^2
 \le \sum_i x_i |p_i-q_i|^2
 \le \varepsilon^2.
$$

This retains the constant one for Euclidean vertex movement.

### 3. Compare the two infima

[WalkStability](WalkStability.lean) transports the shortened walk using
the same abstract endpoints for each step. Its cost increases by at most
$2\varepsilon$ per step. For every original walk of cost $L$,

$$
 d_q(x,y)-2F\varepsilon \le L.
$$

Take the infimum over the original walks and exchange $p$ and $q$.
This proves the claimed absolute-value bound without requiring a
minimizing walk. The general theorem `intrinsic_max` needs only
probability coordinates in each cell and reachability of the two points.

## Consequences and compatibility

| Declaration | What follows |
| --- | --- |
| `uniform_on_disk` | One neighborhood of the diagonal in the placement space controls all point pairs simultaneously. |
| `disk_uniform_limit` and `quotient_uniform_limit` | Convergence of the finitely many corner positions implies uniform convergence of the distance functions pulled back to the abstract disk. This is the distance estimate needed in Section 6.1. |
| `placement_bound` | On an existing positive reference disk, the estimate applies to any two affine placements, including two degenerate ones. |
| `original_bound` | With the reference placement fixed, the original side of the comparison is the given intrinsic metric. |
| `bounds_closed` | All the lower bounds and side caps of `Perturb.Within` define a closed set at fixed incidence. |
| `objective_continuous` and `tiebreak_continuous` | The weighted sum of squared distances and squared distance of corners 0 and 2 vary continuously. |
| `fan_distance_eq` and `fan_bound` | The abstract formula agrees with the earlier `Perturb.fanDist` for all placements. For $n+1$ corners the fan has $n-1$ faces. |

These consequences appear in [UniformDegeneration](UniformDegeneration.lean),
[PlacementStability](PlacementStability.lean) and [FanCollapse](FanCollapse.lean).

## Equality with two collapsed triangles

[SharpCollapse](SharpCollapse.lean) uses faces $012$ and $023$. In the
first placement all vertices are at the origin. In the second placement
corners $0,2$ are at $(-1,0)$ and corners $1,3$ are at $(1,0)$.
Both faces become segments and their common edge becomes the left
endpoint. The two right endpoints coincide in the development.

The function $f(x)=2(x_3-x_1)$ has slope of absolute value one along
each segment. It vanishes on their shared endpoint. Thus every walk
from corner 1 to corner 3 costs at least $f(3)-f(1)=4$. The upper bound
gives equality since $F=2$ and $\varepsilon=1$. The declarations
`Example.distance_four` and `Example.equality_case` prove this exactly.
Consequently no smaller universal coefficient than 2 in a bound of
the form $cF\varepsilon$ works for all the allowed degenerations.

## Reproduction and scope

Use the [build commands](README.md), then run
`lake env lean DegenerationAudit.lean`. The supplied report
`degeneration-audit-output.txt` covers 81 theorems in nine new source
modules. The six reports together cover 784 declarations.

The formalization uses the finite-walk definition in Draft 4 and
constructs its zero-distance metric quotient. The [next proof guide](Section51B.md)
covers compactness and selection. The [degenerate reduction](Section51C.md) uses this same walk quotient.
An independent construction by iterated metric gluing remains a separate task.
Theorem 1.1 remains open in this project.
