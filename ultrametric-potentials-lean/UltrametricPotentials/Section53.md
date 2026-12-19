# Sections 5.2–5.3 of Draft 3 · First variation and equilibrium

**A constrained local minimum yields the routed equilibrium stress.**
The assumptions are a realized positive triangulated disk, strictly
positive pair weights, admissible distances, and strict lower bounds on
all nonconsecutive pairs. The minimum can be local within the given
triangulation. The proof includes the sign of the side multipliers.

The result joins the two earlier proofs. Under these assumptions
[Lemma 5.1](Section5.md) forces strict convexity, and projection at each
vertex forces every boundary side to be tight. With at least four
corners and the additional comparison and tie-break against feasible
fans, [Lemma 5.2](Section52.md) and [Section 5.4](Section54.md) then
force an active diagonal. No stationarity hypothesis is needed in this
last statement.

## What to check

The [entry points](MinimumEquilibrium.lean) are in
`UltrametricPotentials.Moments.Vary`. The index `n` is the last index,
so the disk has $n+1$ corners numbered $0,\ldots,n$.

| Theorem | Conclusion |
| --- | --- |
| `stationary_at_minimum` | Some multipliers make the routed linear form vanish on every displacement, with the correct sign on slack sides. |
| `equilibrium_at_minimum` | The same stress satisfies both equilibrium equations at every corner, the visible and invisible diagonal laws, and strict positivity on slack sides. |
| `angles_and_sides` | Under diagonal slack, every angle lies in $(0,\pi)$ and every boundary side realizes its lower bound. This covers triangles. |
| `selected_active` | With at least four corners and the extra fan comparison, a nonconsecutive pair attains its lower bound. Diagonal slack is absent from the hypotheses. |
| `selected_visible` | If the lower bounds are symmetric and ultrametric, an active diagonal has a straight development and its open geodesic misses the entire boundary. |

Here are two complete uses of the formal results. The first needs
only local comparison. The second adds the fan comparison.

```lean
import MinimumEquilibrium
open UltrametricPotentials UltrametricPotentials.Moments
open UltrametricPotentials.Moments.Perturb UltrametricPotentials.Moments.Vary

variable {X : Type*} [MetricSpace X] {n : ℕ} {D : X → Plane}
  {C : Finset X} {F : Finset (Set X)} {v : ℕ → X}
  {T : Triangulation (D ∘ v) n} {b cap w : Moments.Table}

example (M : Indexed D C F v T) (faces : Triangular D v n F)
    (size : 2 ≤ n) (pos : PositiveWeights n w)
    (old : Within n b cap (corners v)) (slack : Slack n b (corners v))
    (minim : LocalMinimum D F v n b cap w) :
    ∃ η, Equilibrium (D ∘ v) n (routedStress C v n w η) ∧ Sign v n b η := by
  obtain ⟨η,h,e,_⟩ := equilibrium_at_minimum M faces size pos old slack minim
  exact ⟨η,e,h⟩

example (M : Indexed D C F v T) (faces : Triangular D v n F)
    (size : 3 ≤ n) (pos : PositiveWeights n w)
    (old : Within n b cap (corners v)) (minim : LocalMinimum D F v n b cap w)
    (selected : Selected n b cap w (corners v) (D (v 0))) :
    Active n b (corners v) :=
  selected_active M faces size pos old minim selected
```

## 1. The exact geometric and minimum assumptions

Write $p_i=D(v_i)$ and $d_{ij}=\operatorname{dist}_X(v_i,v_j)$.
The [indexed disk](IndexedDisk.lean) carries the original intrinsic
metric, a finite collection of closed cells, a development and the
incidence and ordering data used in Lemma 5.1. Developments may overlap.
[Triangular](TriangleCharts.lean) specifies that each closed cell has
three marked corners, admits a positive ordering, and every point
develops to a convex combination of the three corners. Convexity of
the cell is already part of the original metric hypotheses.

For a new vertex placement $q$, [Placement](CompatibleCharts.lean)
requires the prescribed values at the corners and affine interpolation
on each cell. The determinant formulas for barycentric coordinates
agree on overlaps. Indeed, each shared point lies between two common
marked points, so its two expressions agree by linear interpolation.
The [existence and uniqueness proof](MeshPlacement.lean) shows that
this gives exactly one placement on the whole abstract disk for each $q$.

For this placement, take the infimum of sums of Euclidean step lengths
over walks in which each step stays in one closed cell. Thus overlapping
images cannot introduce shortcuts between unrelated points. The original
corner table is recovered at $p$ by `original_travel`. On every common
cell the new distance equals the new Euclidean distance by `sameCell`.

`Within` requires $b_{ij}\le d_{ij}$ for all $i<j$ and $d_e\le c_e$
on sides. `Slack` means $b_{ij}<d_{ij}$ on every diagonal.
`LocalMinimum` compares $Q=\sum_{i<j}w_{ij}d_{ij}^2$ with the walk
objective of all sufficiently close feasible placements fixing corner
zero and preserving every originally positive oriented triple. This
last condition includes all faces and holds in a neighborhood of $p$.
The independent `Selected` hypothesis compares against all feasible
positive fans with the same root. It requires $Q$ to be minimal and,
in case of equality, requires $d_{02}^2$ to be minimal too. Neither
assumption contains any derivative, stress or multiplier hypothesis.

## 2. A comparison that tolerates changes of shortest path

The draft argues that each straight part of an old route persists
through the same sequence of faces. The formal proof uses a weaker
fact. Split an old minimizing route into steps in closed cells, keeping
the old crossing points as material points of the triangulation. Transport
each such point using its fixed barycentric coordinates. The transported
walk can bend. It is always a competitor for the new distance.

For a motion with vertex velocities $u$, the crossing point velocities
are the same barycentric combinations of $u$. On a straight piece from
$A$ to $B$ through $Z=(1-\lambda)A+\lambda B$, $0<\lambda<1$, both
unit directions equal $e=(B-A)/|B-A|$. The length derivative is

$$
 e\cdot(\dot Z-\dot A)+e\cdot(\dot B-\dot Z)
 =e\cdot(\dot B-\dot A).
$$

This is [slope_split](StraightVariation.lean). Zero-length steps are
removed separately. [RoutePartition](RoutePartition.lean) proves that
a cut at an intervening marked corner partitions the route pieces
without duplicating any of them. [RouteMajorant](RouteMajorant.lean)
then inducts on the number of intervening corners.

For any vertex motion with a first-order expansion, the resulting function
$g(t)=\sum_{a<b}w_{ab}L_{ab}(t)^2$ is an upper bound for the intrinsic
objective. Equality holds at zero. A piece $ij$ of the old route $ab$
contributes

$$
 w_{ab}\frac{d_{ab}}{d_{ij}}\,
 2(p_j-p_i)\cdot(u_j-u_i).
$$

Here $d_{ij}=|p_j-p_i|>0$. Summing yields exactly the draft's $\tau$.
[EnergyMajorant](EnergyMajorant.lean) proves

$$
 g'(0)=W(u)=\sum_{i<j}\tau_{ij}\,\mathrm d s_{ij}[u],
 \qquad s_{ij}=|p_j-p_i|^2.
$$

[Rate](VariationRate.lean) expresses the derivative by writing
$g(t)=g(0)+t h(t)$ near zero with $h$ continuous at zero and
$h(0)=g'(0)$. A touching upper bound along each test motion is sufficient.
This argument makes no claim about differentiability of the intrinsic
shortest path or persistence of the old face sequence.

## 3. Feasibility and independent side lengths

A competing walk may cross a face many times. Here is the estimate
behind [Path.loss](CellWalk.lean). Suppose a single step in one face can
lose at most $\delta$ in length. For a prefix ending at $y$ of new cost
$L$, let $S$ be its set of visited faces. Inductively maintain

$$
 d(a,y)\le L+|S|\delta,\qquad
 d(a,z)\le L+|E(y)-E(z)|+|S|\delta
 \quad(z\text{ in any visited face}).
$$

The second inequality handles a return to a previously visited face.
For a new face pay one additional $\delta$. The triangle inequality
propagates both estimates. Taking the infimum gives
$d_{\rm new}(a,b)\ge d_{\rm old}(a,b)-|F|\delta$.
If each vertex coordinate moves by at most $\varepsilon$, barycentric
averaging bounds the displacement of any material point by $2\varepsilon$.
Thus $\delta=4\varepsilon$ works and every strict diagonal bound stays
strict, as proved in [BarycentricMotion](BarycentricMotion.lean).

To vary the squared side lengths, [CycleLift](CycleLift.lean) finds a
nonflat corner of an ear. Omit it temporarily, grow the two arms of the
open chain by rescaling edges to the requested lengths, then close the
cycle at the missing corner by the two-circle construction. Two facts
follow.

* `Regular.onto` realizes arbitrary side rates $m_e$ at first order.
* `Regular.realize` lifts every compatible velocity to an actual motion
  with $s_e(t)=s_e(0)+tm_e$ for all sides near zero.

Subtracting the motion of the root changes no relative velocity.
[RootedTests](RootedTests.lean) checks the root, orientation and every
lower and upper bound on the required side of zero.

## 4. Multipliers and equilibrium

If all side rates vanish, both signs of $t$ are feasible, whence the
touching upper bound gives $W(u)=0$. For a velocity $u^e$ with rate
$-1$ on just side $e$ and zero on the other sides, positive $t$ is feasible
whenever $b_e<d_e$. Any upper cap continues to hold. Thus
$W(u^e)\ge0$ and $\eta_e=-W(u^e)\le0$ on such sides.

For any $u$, the velocity $u+\sum_e\mathrm d s_e[u]u^e$ preserves all
sides to first order. Linearity gives $W(u)=\sum_e\eta_e\,\mathrm d s_e[u]$.
This is the [multiplier proof](SideMultipliers.lean). Set
$\sigma=\tau-\eta$ on sides and $\sigma=\tau$ on diagonals. Testing the
two coordinate directions at each corner now gives

$$
 \sum_j\sigma_{ij}(p_j-p_i)=0 \quad\text{for every }i .
$$

Visible diagonals have positive stress, invisible diagonals have zero
stress and any slack side has positive stress. [TightBoundary](TightBoundary.lean)
projects this equation onto the inward normal of the preceding side,
using the strict convexity from Lemma 5.1. The other incident side
must have nonpositive stress. Consequently it is tight.

## 5. Scope and reproducibility

The verification starts with a realized positive indexed triangulation
and the stated minimum comparisons. Constructing these data from arbitrary
presentations, proving existence of the selected minimizer, reducing
degenerate faces and cutting and gluing the resulting disks remain
separate steps. The general disk theorem and Theorem 1.1 remain open in
this project.

See [README](README.md) for the commands and [VariationAudit](VariationAudit.lean)
for the exact definitions, signatures and checks. The 140 new theorems
are audited in `variation-audit-output.txt`. Five reports cover 703
declarations in all. The build uses Lean 4.19.0 and Mathlib v4.19.0.

