# All eligible edges form a connected plane graph

**Draft 8 · Section 6.4, page 23 · Task E1 · Lean 4.19.0 · Version 0.21.0**

For every finite set of distinct sites in the Euclidean plane, take **all** pairs whose distance is their bottleneck distance. Lean proves that these straight segments connect the sites, that their closed diameter disks contain only their endpoints among the sites, and that any two different segments meet precisely at their common endpoints. This includes ties, cocircular sites and collinear sites.

The main result is `UltrametricPotentials.EligibleGraph.task_E1` in `EligibleEmbedding.lean`. The theorem `unique_plane_graph` also constructs the unique bottleneck table from the placement. No spanning tree, triangulation or general position hypothesis is an input.

## Exact hypotheses and conclusions

Write $p_i=p(i)$ and $d_{ij}^2=\|p_i-p_j\|_2^2$. The hypothesis `IsBottleneck p b` says that $b$ is nonnegative and, for $s\ge 0$, $b_{ij}^2\le s$ holds exactly when a finite chain from $i$ to $j$ exists with every step of squared length at most $s$. With `Function.Injective p`, the sites are distinct. The relation `Eligible p b i j` from `Theorem11.lean` requires $i\ne j$ and $d_{ij}^2=b_{ij}^2$.

| Field of `PlaneGraph` | Guaranteed property |
|---|---|
| `symmetric` | Reversing an eligible edge preserves eligibility. |
| `connected` | Every pair of indices has a finite path of eligible edges. |
| `level` | At any squared threshold, deleting all ineligible edges preserves reachability. |
| `diameter` | For $M=(p_i+p_j)/2$, a site $p_k$ satisfies $4\|p_k-M\|_2^2\le d_{ij}^2$ exactly when $k=i$ or $k=j$. |
| `no_site` | No site lies on the open segment of an eligible pair. |
| `meet` | Different unordered pairs have closed-segment intersection exactly equal to the image under $p$ of their common indices. |

`distSq` is the Euclidean quadratic form on `ℝ × ℝ`. The Lean development uses Mathlib's vector-space segments and identifies them with the disk development's `Moments.Reduce.seg` in `disk_segment`. This avoids relying on the default product metric.

## Why the proof works

### Connectivity at every threshold

A pair is eligible exactly when it has minimum length among the edges crossing some cut. For the forward implication, take the indices reachable from the first endpoint by steps strictly shorter than the pair. Eligibility excludes the second endpoint. A shorter crossing edge would enlarge that reachable set. Conversely, a strictly shorter chain between the endpoints of a minimum crossing edge would itself have to cross the cut, a contradiction. Every tied minimum works.

Fix a threshold $s$ and a starting site. Suppose some site reachable at that threshold cannot be reached using eligible steps at the same threshold. An unrestricted path must leave the set reachable by eligible steps. A minimum edge across this cut is eligible and at most as long as that exit step. It gives an eligible step out of the reachable set, which is impossible. In particular the pair $i,j$ has an eligible path already at $s=b_{ij}^2$.

### Closed diameter disks

For the segment $AB$ define $Q_{AB}(X)=(X-A)\cdot(X-B)$. Then
\[
2 Q_{AB}(X)=\|X-A\|_2^2+\|X-B\|_2^2-\|A-B\|_2^2,
\qquad
Q_{AB}(X)=\|X-(A+B)/2\|_2^2-\|A-B\|_2^2/4.
\]
If a third site $X$ lies in the closed disk, then $Q_{AB}(X)\le 0$. Both squared distances to the endpoints are positive, so each is strictly less than $\|A-B\|_2^2$. The two steps through $X$ contradict eligibility. This also excludes a third site on the circumference.

### Exact intersections

Take $AB$ eligible. Let $CD$ be any chord between sites on a circle of center $O$ and squared radius $r$, with no sites in its open disk. Consider
\[
F(X)=Q_{AB}(X)-(\|X-O\|_2^2-r).
\]
The quadratic terms cancel, so $F$ is affine. It is nonpositive at $A,B$, hence on the whole closed segment $AB$. At $C,D$ it equals $Q_{AB}$, which is nonnegative. When the unordered pairs differ, at least one value is positive. Thus $F>0$ on the open segment $CD$. Any common point must be $C$ or $D$ and, by the diameter result, must also be $A$ or $B$. Every common endpoint belongs to both closed segments.

This proves the claim for two eligible edges by using the second edge's diameter circle. It also treats overlaps and shared endpoints without a separate angle or quadrilateral argument.

## A consequence for triangulation

`forced_endpoints` proves the following. Suppose $S$ indexes sites on one circle whose open disk contains no site of the full placement. If $\operatorname{conv}(p(S))$ meets the open eligible segment $AB$, then **both endpoint indices belong to $S$**.

For instance, if $A$ is omitted, the affine function above is nonnegative on $p(S)$ and its only possible zero there is $B$. The set where $F\ge 0$ and $F=0$ implies $X=B$ is convex. Hence the same conclusion holds throughout the cell. A point on the open eligible segment would have to equal $B$, which is impossible. Reversing the edge gives the other endpoint.

Applying this to the midpoint proves `forced_pair`. Any cover of the site convex hull by triangles with empty open circumdisks necessarily includes every eligible pair as a triangle side. Such a cover is an explicit hypothesis. For a cell with more than three vertices the statement only asserts membership of both indices.

## Using the results

The following examples typecheck after the project is built.

```lean
import EligibleEmbedding
open UltrametricPotentials UltrametricPotentials.EligibleGraph

variable {n : ℕ} {p : Sites n} {b : Table n}
variable (hp : Function.Injective p) (hb : IsBottleneck p b)

example : PlaneGraph p b := task_E1 hp hb

example (i j : Fin n) : AtLevel p b (b i j ^ 2) i j :=
  hb.eligible_bottleneck i j

example {i j k : Fin n} (e : Eligible p b i j) (ki : k ≠ i) (kj : k ≠ j) :
    distSq (p i) (p j) < 4 * distSq (interpolate (p i) (p j) (1/2)) (p k) :=
  (empty_diameter hp hb e).outside ki kj

example {i j k l : Fin n} (e : Eligible p b i j) (f : Eligible p b k l)
    (d : ({i,j} : Finset (Fin n)) ≠ {k,l}) :
    segment ℝ (p i) (p j) ∩ segment ℝ (p k) (p l) =
      p '' (({i,j} : Set (Fin n)) ∩ {k,l}) :=
  (task_E1 hp hb).meet e f d
```

## Checks and scope

`EligibleChecks.lean` proves that all four sides of a unit square are eligible, that adjacent sides meet at the common vertex and opposite sides are disjoint, and that both diagonals are ineligible. The diagonals satisfy the weaker empty-open-disk criterion and cross. For three equally spaced collinear sites, exactly the two successive gaps are eligible up to reversal.

The six new modules are `EligibleConnectivity`, `EligibleDiameter`, `EligibleSeparation`, `EligibleCells`, `EligibleEmbedding` and `EligibleChecks`. The `EligibleAudit.lean` report covers 63 new declarations, including 53 theorems. The cumulative archive includes 256 source modules and 21 audit reports covering 1,953 distinct declarations. The explicit axiom reports use only `propext`, `Classical.choice` and `Quot.sound` or subsets thereof.

To reproduce the checks from the extracted `UltrametricPotentials` directory, use the supplied toolchain and matching Mathlib release.

```sh
lake update
lake build
lake env lean -DwarningAsError=true EligibleAudit.lean
lake env bash verification/replay.sh
```

The archive includes `eligible-audit-output.txt` and `verification/kernel-replay.txt`. The replay checks project declarations against the imported Lean and Mathlib environment and excludes unsafe or partial entries. The verification run reused previously compiled unchanged modules, rebuilt the relevant dependencies and all six additions, and replayed the combined project.

**Scope.** Task E1 proves the connectivity used in Section 6.4 directly. It does not formalize the separate assertion about containing a minimum spanning tree. The remaining plane argument needs a triangulation with all sites, including collinear boundary sites, the dual forest and disk construction, and the final gluing and extension steps. Theorem 1.1 remains open in this Lean project.
