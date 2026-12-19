# Draft 4 · Realizing a positive abstract triangulation

**Every recursively triangulated polygon with strictly positive oriented faces has an indexed intrinsic realization on its own walk quotient.** The construction uses the same space, corner distances and indexing as the compact minimization in Sections 5.1–5.2. Different faces may have identical planar images.

The main theorem is [`Realize.positive_realization`](PositiveRealization.lean). Its inputs are a pattern $T$ with corners $0,\ldots,n$ in cyclic order, a placement $p$ and the inequalities

$$
  \det(p_j-p_i,p_k-p_i)>0
    \qquad (i<j<k,\ \{i,j,k\}\in T).
$$

Here $n+1$ is the number of corners. [`Pattern`](PolygonPatterns.lean) requires $2\le n$ and a recursive subdivision of the boundary interval. Each subdivision chooses the triangle at the base and recursively subdivides the two smaller intervals. This encodes an abstract polygon with all vertices on the boundary.

## What Lean constructs

Write $X$ for `T.boundary.Space p`. It is the quotient of the abstract union of simplices by zero walk distance. Each step of a walk lies in one face and costs the Euclidean length of the developed step.

The theorem constructs a development $D$, a finite set of marked corners $C$, a finite family of faces $F$, a corner map $v$ and a triangulation $R$ on $X$. These satisfy both existing predicates [`Indexed`](IndexedDisk.lean) and [`Matches`](CornerCharts.lean). For all valid indices,

$$
   D(v_i)=p_i,\qquad d_X(v_i,v_j)=\operatorname{cornerDist}(T,p,i,j).
$$

The theorem also supplies compactness and the project's [CAT(0) comparison](IntrinsicCAT.lean), expressed by constant-speed segments and the squared-distance convexity inequality. [`Model.materialHomeomorph`](MaterialTopology.lean) proves that the original quotient projection is a homeomorphism from the abstract union of simplices with its barycentric subspace topology. The topological comparison here is with that union. A separate classification by a round closed disk is unnecessary for `Indexed`.

The following examples compile against the archive.

```lean
import OverlapCheck
open UltrametricPotentials UltrametricPotentials.Moments
open UltrametricPotentials.Moments.Present UltrametricPotentials.Moments.Realize
variable {n : ℕ}

example (T : Pattern n) (p : Vary.Config) (pos : StrictFaces T.faces p) :
    Function.Bijective (T.boundary.project p) :=
  material_bijection pos

example (M : Model n) :
    Indexed M.dev M.marks M.faces M.mark M.triangulation ∧
    Matches M.dev M.mark M.faces M.pattern :=
  ⟨M.indexed,M.matching⟩

example (M : Model n) (x : Collapse.Point M.pattern.faces) :
    M.materialHomeomorph x = M.pattern.boundary.project M.p x :=
  M.homeomorph_project x

example {z : Presentation n} {b cap w : Moments.Table}
    (h : Winner b cap w z) (positive : StrictFaces z.1.faces z.2)
    (size : 3 ≤ n) (pos : PositiveWeights n w) :
    Perturb.Active n b (table z) :=
  positive_active h positive size pos

example {z : Presentation n} {b cap w : Moments.Table}
    (h : Winner b cap w z) (positive : StrictFaces z.1.faces z.2)
    (size : 3 ≤ n) (pos : PositiveWeights n w) (ultra : Vary.UltraBounds n b) :
    ∃ i j, i+1 < j ∧ j ≤ n ∧ (0 < i ∨ j < n) ∧
      table z i j = b i j ∧ VisibleOn z i j :=
  positive_visible h positive size pos ultra
```

## Why the construction works

**1. The walk metric separates abstract points.** Represent a point by its full vector of barycentric coordinates, zero off its supporting face. Positive area makes the inverse chart of each face affine with finite Lipschitz bounds. Fix a coordinate $\ell$ and sum the nonnegative bounds over the finitely many faces. This gives a single $C_\ell$ for every walk step. The triangle inequality along a walk, followed by the infimum over walks, gives

$$
     |x_\ell-y_\ell|\le C_\ell\, d_X([x],[y]).
$$

Zero distance implies equality of every coordinate. This argument applies even when different faces cover the same planar region. The constants can depend on the placement and need not stay bounded near a collapse. See [PositiveSeparation](PositiveSeparation.lean) and [MaterialDisk](MaterialDisk.lean).

**2. Faces retain their geometry.** The unique representative of a quotient point determines its support. The intersection of two tiles is exactly the tile on the common indices. The development maps each face isometrically onto the whole corresponding Euclidean triangle. The marked corners recover its three indices, so the face count is preserved. A simplex is closed in the compact product of unit intervals. Projection is continuous on each simplex, and finitely many such images cover $X$. The coordinate bound above gives continuity of the inverse projection. Compactness of $X$ and the Hausdorff property of the barycentric model then give the homeomorphism. See [CompactTiles](CompactTiles.lean) and [MaterialTopology](MaterialTopology.lean).

**3. Each recursive gluing separates the entire family.** For a listed edge $i<j$, the two index sets are $[i,j]$ and the complement of $(i,j)$ among the corners. Noncrossing of the recursive subdivision forces every face into one of them. The corresponding regions meet exactly in the closed edge. This checks the global separation required at each node of [`FaceTree`](PolygonMetric.lean), even in the presence of other branches. A walk projects to a broken line of the same length, and the infimum property supplies arbitrarily close approximations to each distance. See [PolygonIncidence](PolygonIncidence.lean), [IndexedSeams](IndexedSeams.lean) and [RealizedLengths](RealizedLengths.lean).

**4. Actual adjoining faces lie on opposite sides of a seam.** A shared, unmarked point of distinct faces has two common indices $i,j$. Their third vertices lie on opposite boundary arcs. Positivity in cyclic order gives opposite signs of the two oriented areas with base $p_ip_j$. On either triangle with third vertex $k$, write $x_k$ for the barycentric weight of that vertex. The signed double area at the point is

$$
  \det(p_j-p_i,D(x)-p_i)=x_k\det(p_j-p_i,p_k-p_i).
$$

This gives the two closed half-planes. At parameter $0<t<1$ the developed edge contains the relative open interval of radius $\min(t,1-t)\|p_j-p_i\|_2$ about the point. This verifies the neighborhood clause of `Opposite`. See [CornerIntersections](CornerIntersections.lean), [SharedInterval](SharedInterval.lean) and [OrientedSeams](OrientedSeams.lean).

## A test with complete overlap

[OverlapCheck](OverlapCheck.lean) uses seven corner occurrences in a fan centered at $p_0=(0,0)$. The other six are
$(1,0),(0,1),(-1,0),(0,-1),(1,0),(0,1)$ in order.
All five triangles have positive oriented area. Triangles $012$ and $056$ have exactly the same developed image. Lean checks that the faces are distinct, their centroids develop to the same point at positive intrinsic distance from one another, and the same phenomenon occurs at corners 1 and 5. Identifying points by planar coordinates would fail this test.

## Consequences and remaining work

[PositiveMinimum](PositiveMinimum.lean) applies the construction to a selected minimizer, including the tie-break in [`Winner`](SelectedMinimum.lean).

- `positive_active` gives a tight internal diagonal at every positive selected minimum with at least four corners and strictly positive pair weights. This step uses no ultrametric inequality.
- `positive_visible` additionally assumes symmetry and the ultrametric inequality for the lower bounds. The developed endpoint distance equals the intrinsic distance, and the open geodesic avoids all corners and boundary sides.
- `selected_alternative` starts with a nonempty feasible family under the same size, weight and ultrametric conditions. It returns a selected minimum with a zero-area face or a visible tight diagonal. Strict positivity of a selected minimum is not automatic.

The construction also gives flat charts and the Section 4 extension theorem for a compact nonempty CAT(0) target and finite short data containing all marks. This does not supply the probability-valued maps with prescribed traces required by [`MetricCases`](DiskReduction.lean). The full simultaneous extension theorem remains open in the project.

**Next step.** A visible tight diagonal may cross several original faces. Verify that cutting along it yields two smaller polygons with the ambient distances, triangulate them using their existing corners, then glue the maps using their common tight trace. The proof of separation above applies to listed edges. It does not yet give this assertion for every visible diagonal.

## Reproduction

Use the [build instructions](README.md) and run `lake env lean RealizationAudit.lean`. The [audit source](RealizationAudit.lean) prints the exact interfaces and checks the axiom dependencies of all 108 new theorems. The captured output is in `realization-audit-output.txt`. Version 0.9.0 contains 153 source modules and nine audits covering 1,158 distinct declarations.

