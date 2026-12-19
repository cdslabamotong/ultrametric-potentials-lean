# Intrinsic extension on a flat polygonal disk

The entry point is [PolygonMetric.lean](PolygonMetric.lean). It proves
Lemma 4.1 of Draft 2 for a metrically realized finite assembly of flat cells.
Each source distance is measured in the assembly. The target may be any
nonempty compact CAT(0) metric space.

## Using the result

```lean
import PolygonMetric
open UltrametricPotentials UltrametricPotentials.Intrinsic

example {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace Y] [Nonempty Y] {v : X → Plane}
    {C A : Finset X} {F : Finset (Set X)}
    (m : Polygon v C F) (G : CAT Y) (sub : C ⊆ A)
    (g : A → Y) (lip : ∀ i j : A, dist (g i) (g j) ≤ dist i.val j.val) :
    ∃ f : X → Y, (∀ i : A, f i.val = g i) ∧
      ∀ a b, dist (f a) (f b) ≤ dist a b :=
  polygon_extension m G sub g lip
```

The result `disk_extension_set m.mesh G` allows any subset containing the finite
corner set, including an infinite subset. The conclusions give a single
function on all of X that agrees with the prescribed data and satisfies
the original bound on every pair.

## What the hypotheses mean

All the Section 4 declarations are in `UltrametricPotentials.Intrinsic`.
The definitions and their consequences are separated so that a geometric
application can start at whichever level it has already established.

| Theorem | Source data |
| --- | --- |
| `polygon_extension` | `Polygon v C F` with intrinsic distance given by lengths of broken lines |
| `disk_extension` | `Mesh v C F` on an intrinsic metric space X |
| `flat_extension` | `CAT X`, continuous development v, and isometric neighborhoods off C |
| `intrinsic_extension` | `CAT X` and `Development v C`, the two global metric facts below |

Use `Polygon.mesh` to pass from the first formulation to the second.
The last three have arbitrary-set versions called `disk_extension_set`,
`flat_extension_set` and `extend_set`, respectively.

The structure `CAT Y` in [IntrinsicCAT.lean](IntrinsicCAT.lean) specifies a
constant-speed segment between any two points. Writing p(t) for the
segment from a to b, it requires the usual CAT(0) inequality for each
third point z and every 0 ≤ t ≤ 1.

$$
d(z,p(t))^2 \le (1-t)d(z,a)^2 + t d(z,b)^2 - t(1-t)d(a,b)^2.
$$

The finite set C consists of marked points of X. Repeated occurrences in
different sheets remain distinct points of X even if they have equal
developed coordinates. The definition of `Mesh` requires the following
metric and geometric data.

* F is a finite family of closed cells. On each cell the development v
  preserves distances, and every chord between two developed points lifts
  to the cell. A closed Euclidean triangle is the intended example.
* A finite tree of gluing operations gives X. At each operation with
  pieces U and V, the intersection contains metric interpolants between
  its points. For every a in U and b in V there is p in the intersection
  with d(a,b) = d(a,p) + d(p,b). This is the intrinsic length formula at
  a convex seam. Both conditions are explicit in `Seam`.
* If distinct cells meet at z outside C, they develop into opposite closed
  half-planes through v(z). Their common part develops onto at least an
  open interval of the dividing line about v(z). This is `Opposite`.
  The condition is applied only to cells actually meeting in X.

The `Polygon` formulation derives the seam formula. At each gluing,
the common edge is a compact Euclidean cell. The predicate `Separates`
requires a cut of the full family into two sides L and R whose intersection
is that edge. Each face lies on one side and the two subtrees lie on
their respective sides. This describes cutting the original tree even
when the present gluing occurs below its root.

In `LengthMetric` the distance between any pair can be approached
arbitrarily closely by finite broken lines whose steps lie in individual
faces. The triangle inequality gives the reverse bound in
`BrokenLine.bound`. Each line across a cut passes through a point of
the edge, by induction on its steps. The continuous sum of distances
to the two endpoints attains a minimum on the compact edge. It is at
most the length of every such line, so it equals the intrinsic distance.
This proves `Separates.realize`. Convexity of the edge supplies its own
interpolants, completing `FaceTree.assembly`.

In the manuscript's model, use the closed faces for F and all vertex
occurrences for C. The common interval comes from the interior of a shared
edge. Gluing subtrees of the triangle adjacency tree supplies the seams.
This formalization starts with the realized metric space and the stated
cell data. Construction of the quotient metric and verification of this
input from a combinatorial list of triangles are outside the formalization.

## How the proof works

### 1. Derive the source comparison and locate every possible bend

[MetricPieces.lean](MetricPieces.lean), [GluingSide.lean](GluingSide.lean)
and [Gluing.lean](Gluing.lean) prove the comparison inequality by induction
on the gluing tree. For a side in one piece and a third vertex in the
other, two applications of `Piece.transfer` reduce the inequality to the
seam. For a side crossing the seam at p, move p a small distance toward
the third vertex. The two comparisons for that small segment and the
triangle inequality imply the required comparison at p. Interpolation on
each part of the original side proves the inequality everywhere.
`Piece.toCAT` recovers the constant-speed segments.

[DevelopedMesh.lean](DevelopedMesh.lean) proves that development is
nonexpanding by splitting paths at the seams. In
[MeshCharts.lean](MeshCharts.lean) a short chord joining two incident
faces crosses their common interval. Its crossing lifts to both faces,
so the intrinsic and Euclidean distances agree locally. Closedness and
finiteness exclude every nonincident face from a sufficiently small ball.

[LocalFlatness.lean](LocalFlatness.lean) takes an arbitrary geodesic and
maximizes the squared deviation of its development from the affine chord
with the same endpoints. At an interior maximum outside C, three equally
spaced nearby points develop isometrically. The midpoint identity forces
the velocity of this short stretch to agree with the affine chord velocity.
Hence the full endpoint distance equals the developed chord length.
Consequently every pair failing that equality has a marked point strictly
between its endpoints. For the independent chart formulation,
[FlatDiskExtension.lean](FlatDiskExtension.lean) also derives global
nonexpansion by splitting a shortest violating pair among the endpoints
and the finitely many marked points. These two conclusions form
`Development v C`.

### 2. Replace the fan by a finite subdivision

At a new point x, minimize the largest distance ratio over the compact
target. Write y for a minimizer and λ for the minimum. Suppose λ > 1.
Whenever a is active, the open geodesic from x to a is free of prescribed
points. Indeed an intermediate prescribed point would imply a strict
inequality by nonexpansion of g. Call any such endpoint a free ray.
Since every corner is prescribed, its radial segment develops straight.

For each free ray i set

$$
v_i=\lambda(v(i)-v(x)),\qquad r_i=d_Y(y,g(i)),\qquad
L_i=|v_i|^2-r_i^2\geq 0.
$$

Consider distinct free rays a and b for which the intrinsic distance
exceeds the developed distance. Order them with a nearer to x. Move P
from x to a along the radial segment. The parameter interval is covered
by two closed sets.

* The chord from P to b develops straight.
* Some corner other than b lies between P and b, allowing equality with P.

The first set contains the initial parameter and excludes the last.
Connectedness gives a common parameter. Freeness excludes the endpoints
and ensures that the corner is strictly inside the chord. Source CAT(0)
comparison forces the segment from x to that corner to develop straight.
Take its first prescribed point c. The collinear case would put a
prescribed point on the open ray to b, which is impossible. We obtain

$$
v_c=s v_a+t v_b,\qquad s,t>0,\qquad h=s+t<1.
$$

This is the content of [ChordSweep.lean](ChordSweep.lean) and
[RadialSource.lean](RadialSource.lean). It allows overlapping sheets.
The proof uses no Jordan curve or winding number.

### 3. Obtain strict comparisons for the active pairs

The proof must allow c to be inactive, so its deficit can be positive.
Introduce the following bound for a pair of free rays.

$$
D_{ab}(R,S)=|v_a-v_b|^2+(R-1)L_a+(S-1)L_b .
$$

Take R,S ≥ 1 so that for every interior free ray with coefficients s,t
we have s + tR ≥ 1 and sS + t ≥ 1. Finitely many rays suffice to choose
these constants when the pair is noncollinear. Among the possible
subdivisions choose c minimizing h. Then the same conditions hold on
the two smaller triangles with respective coefficient pairs
(s + tR, 1/h) and (1/h, sS + t). Both absolute determinants strictly
decrease. [RadialInduction.lean](RadialInduction.lean) selects a failing
pair of least absolute determinant in a finite set, so no infinite
descent on arbitrary real numbers is assumed.

Let yᵢ(d) be the point at fraction d along the segment from y to g(i).
The inductive conclusion for a pair is

$$
d_Y(y_a(d),y_b(d))^2 < d^2D_{ab}(R,S)
$$

for all sufficiently small positive d. On a straight chord this follows
at d = 1 from λ > 1 and the original Lipschitz inequality. CAT(0) radial
contraction gives every smaller d. For a split, suppress the coefficients
of each D as specified above. The key cancellation in
[RadialComparison.lean](RadialComparison.lean) is

$$
sD_{ac}+tD_{cb}+(1-h)(r_c^2-sr_a^2-tr_b^2)=stD_{ab}.
$$

Use both child bounds at one common d. Compare $y_a(hd)$ and $y_b(hd)$ through
$y_c(d)$ by the weighted triangle inequality and CAT(0) comparison. The
displayed identity gives the parent bound at hd. Finally radial
contraction applies again. For active a and b the two endpoint deficits
vanish, leaving the strict Euclidean bound. Finiteness permits one scale
d for every distinct active pair.

### 4. Move all active distances down together

[DescentMoves.lean](DescentMoves.lean) uses the strict comparison to
choose positive k slightly smaller than 2d² such that, for all active i,j,

$$
d_Y(y_i(d),y_j(d))^2-d^2(|v_i|^2+|v_j|^2)+k v_i\cdot v_j<0.
$$

Reducing the coefficient makes this strict even on the diagonal.
For sufficiently small t > 0, let wⱼ be the point at fraction t from y to
yⱼ(d). Quadratic comparison and the triangle inequality give a uniform
ε > 0 and κ = tk/d > 0 satisfying

$$
d_Y(w_j,g(i))^2+\kappa v_i\cdot v_j \le |v_i|^2-\varepsilon .
$$

[CommonDescent.lean](CommonDescent.lean) now argues by contradiction.
Start with z = y and V = 0. If a constraint j still fails to decrease,
replace z by its geodesic average with wⱼ using weight 1/(n+1) on the new
point and add vⱼ to V. After n steps the invariant for every active i is

$$
n(d_Y(z,g(i))^2-|v_i|^2)+\kappa V\cdot v_i\le -n\varepsilon.
$$

For the next failing j this implies κ V·vⱼ ≤ −nε. Expanding the square
after adding vⱼ gives, with M the maximum of κ|vᵢ|²,

$$
0\le \kappa |V|^2 \le nM-n(n-1)\varepsilon .
$$

This is impossible for large n. Thus one point improves all active
distances. A short step toward it retains all inactive inequalities and
contradicts minimality. The minimizing λ is therefore at most 1.

### 5. Extend to all points

[IntrinsicOnePoint.lean](IntrinsicOnePoint.lean) gives the one-point
extension for any finite prescribed set containing C. It also handles
the empty set and new boundary points. In
[IntrinsicExtension.lean](IntrinsicExtension.lean), take a maximal graph
containing the original data and satisfying the pairwise inequality.
At any missing source point every finite subfamily of the required
closed balls intersects by the one-point result, adding C to the finite
test set. Compactness gives a point in all the balls, contradicting
maximality. Pairwise nonexpansion makes the graph single-valued.

## Scope and verification

The proof verifies the conclusion of Lemma 4.1 under the explicit metric
presentation described above. It gives an alternative to the fan,
angle-contraction and first-variation argument. It does not certify
Lemma 4.2 or the details of that original argument. The general
simultaneous extension assertion `Theorem11` is still a proposition
awaiting a proof in this project.

See [README.md](README.md) for build commands. [Audit.lean](Audit.lean)
prints the hypotheses, principal results and axiom dependencies. The
included `audit-output.txt` covers 269 declarations through Section 4,
including 118 in the intrinsic extension work. The only reported axioms
are `propext`, `Classical.choice` and `Quot.sound`.
