# A triangulation containing every eligible edge

**Task E2 · Draft 8, Section 6.4, page 23 · Lean 4.19.0 · Version 0.22.0**

For every finite injective placement $p$ in the plane containing a noncollinear triple, Lean proves that its convex hull has a finite straight-line triangulation whose vertices are exactly the given sites. Every triangle has an empty open circumdisk. **One triangulation contains all eligible edges simultaneously**, including ties. Every gap between consecutive sites on a hull side is present, including gaps that are ineligible.

The result is `UltrametricPotentials.Delaunay.task_E2` in `PlaneTriangulation.lean`. The theorem `plane_data` combines it with Task E1 and constructs the bottleneck table as well. No existence theorem for constrained or unconstrained triangulations is assumed.

## What is proved

Write $C(S)=\operatorname{conv}\{p_i:i\in S\}$. A finite family $F$ of unordered sets of indices stores maximal triangles. A subface is any subset of a member of $F$. An edge is a two-element subface, so both incident triangles of an interior edge use the same two site indices.

| Lean statement | Mathematical content |
|---|---|
| `Spans p` | Some triple has nonzero signed double area. This is the noncollinear case of Section 6.4. |
| `Triangulates.triangle` | Each face has exactly three vertices, a positive orientation and the same closed triangle as the disk development's `Moments.Reduce.tri`. |
| `Triangulates.hull` | The union of the closed triangles equals the convex hull, including the boundary. |
| `Triangulates.meet` | For all subfaces, $C(S)\cap C(T)=C(S\cap T)$. This rules out crossings, overlaps and partial side identifications. |
| `Triangulates.site` and `vertices` | Every site occurs. A site lies in a subface precisely when its index belongs to that subface. |
| `Triangulates.incidence` and `interior` | On either specified side of an edge, there is exactly one incident triangle if there is a site strictly on that side. A triangle on that side requires such a site. |
| `Triangulates.boundary` | Every consecutive gap on a supporting line is an edge, with the hull oriented to the left. |
| `EmptyCircles p F` | Each triangle has a circumcircle with all sites on or outside it. Additional cocircular sites are permitted. |
| `Retains F p b` | Each pair satisfying Theorem 1.1's original `Eligible p b i j` is an edge of $F$. |

## Using the formalization

The examples below obtain the triangulation without any geometric existence hypothesis beyond distinctness and a noncollinear triple.

```lean
import PlaneTriangulation
open UltrametricPotentials UltrametricPotentials.Delaunay

variable {n : ℕ} {p : Sites n} {b : Table n}
variable {i j k l : Fin n}

example (hp : Function.Injective p) (span : Spans p) (hb : IsBottleneck p b) :
    ∃ F, Triangulates p F ∧ EmptyCircles p F ∧ Retains F p b := by
  obtain ⟨F,tr,empty,keep⟩ := task_E2 hp span
  exact ⟨F,tr,empty,keep b hb⟩

example (hp : Function.Injective p) (span : Spans p) (hb : IsBottleneck p b)
    (a : Eligible p b i j) (d : Eligible p b k l) :
    ∃ F, Triangulates p F ∧ Edge F i j ∧ Edge F k l := by
  obtain ⟨F,tr,_,keep⟩ := task_E2 hp span
  exact ⟨F,tr,keep b hb a,keep b hb d⟩

example {F : Finset (Set (Fin n))} (tr : Triangulates p F)
    (gap : BoundaryGap p i j) : Edge F i j :=
  tr.boundary gap
```

## Proof

### 1. Refine the lifted heights

Set $h_i=\|p_i\|_2^2$. For a noncollinear ordered triple $i,j,k$, write $L^h_{ijk}$ for the affine function interpolating its three heights. The signed gap at a fourth site is $h_l-L^h_{ijk}(p_l)$. A triangle is lower if its interpolant lies below or at all site heights.

`generic_refinement` constructs auxiliary heights $w$ with two properties. All strictly negative original gaps remain negative, and every gap involving a fourth site outside the triple is nonzero. Consequently every lower triangle for $w$ was lower for $h$, and every lower triangle for $w$ has exactly three contacts.

For each of the finitely many tests in turn, raise its fourth height slightly. That test's gap increases by exactly the chosen amount. Continuity and finiteness allow one positive amount preserving all previously nonzero gaps and all negative signs. The positions $p_i$ never move.

### 2. Prove coverage by finite maximization

For any affine minorant $f$ of $w$ and any affine direction $g$ positive at some site, set

$$
t=\min_{g(p_l)>0}\frac{w_l-f(p_l)}{g(p_l)}.
$$

Then $f+tg$ remains a minorant and has a contact at a minimizing site. Starting with the minimum constant height, tilt about a first contact and then about two contacts. The noncollinear triple guarantees that directions reaching a new contact exist. This gives the first lower triangle.

Fix $X$ anywhere in the convex hull. Among the finitely many lower triangles choose one maximizing its interpolant at $X$. If $X$ were outside it, some oriented edge would separate $X$ from the opposite vertex. Choose $g$ as signed double area with respect to this edge, positive at $X$. Affinity implies that $g$ is positive at some site. It vanishes at the edge endpoints and is negative at the third vertex. All sites with $g>0$ therefore have strictly positive gaps, so $t>0$. The new lower triangle has strictly greater value at $X$, a contradiction. This argument includes points on hull edges and at sites.

### 3. Check intersections and incidence

Every subface can be exposed as the exact contact set of an affine minorant. Start with the supporting plane of a containing triangle. Change its values by zero on the desired vertices and by a sufficiently small negative amount on the other vertices of that triangle. The strict gaps outside the triangle persist.

For subfaces $S,T$ compare their two minorants on $C(S)$ and $C(T)$. Each dominates the other on its own cell, so they agree at an intersection point. Equality on $C(S)$ is confined to the convex hull of the equality generators, which are precisely the common indices. This proves the exact intersection rule.

To find an incident triangle on one side of a directed edge, tilt its exposing plane in the signed area direction. A site on that side guarantees a new contact. Two distinct possible apices on the same side would require a positive tilt from one supporting plane to the other that exceeds the first apex's prescribed height. This proves uniqueness.

### 4. Recover the original geometry

A lower plane $f(x,y)=ax+by+c$ for the original heights gives the circle with center $O=(a/2,b/2)$ and squared radius $r=c+\|O\|_2^2$. For each site,

$$
\|p_l-O\|_2^2-r=h_l-f(p_l)\ge 0.
$$

The three triangle vertices give equality. A site in the triangle must be one of its vertices. Indeed, for a putative extra site $P$ the affine function $\|X-P\|_2^2-(\|X-O\|_2^2-r)$ is strictly positive at all three vertices and nonpositive at $P$. This contradicts convexity. Coverage now gives every site as a vertex.

For a consecutive boundary gap, take its midpoint in a covering triangle. Signed area along the supporting line shows that this point lies in the convex hull of the triangle vertices on that line. All other sites on the line are strictly outside the gap's diameter disk. Comparing the two circle powers on the line forces both endpoints into that triangle. This proof permits sites away from the line to lie inside the diameter disk.

Finally `EligibleGraph.forced_pair` from Task E1 applies to the empty-circle cover. The triangle covering the midpoint of each eligible segment must include both endpoints. The chosen family works for all eligible pairs at once.

## Regression theorems

- `square_test` proves that all four sides of a unit square occur and exactly one of the two diagonals occurs. The circle through all four vertices creates a genuine tie.
- `base_test` uses $(0,0),(2,0),(4,0),(1,1)$. The two base gaps are present, the long base skipping the middle site is absent, and the first gap is ineligible. Its diameter circle passes through $(1,1)$.

## Source map and verification

| Modules | Results |
|---|---|
| `LiftPlane`, `LiftTies` | Affine interpolation and generic refinement |
| `LiftPivot`, `LiftHull`, `LiftCover` | Finite minimization, affine comparisons and hull coverage |
| `LiftFaces`, `LiftCircle` | Exposed subfaces, intersections, original circles and site membership |
| `LiftIncidence`, `LiftBoundary` | Incidence on each side and consecutive hull gaps |
| `PlaneTriangulation`, `PlaneChecks` | Main theorem, combined E1–E2 result and examples |

The project includes eleven new source modules and `PlaneAudit.lean`. The new audit checks 88 declarations, of which 65 are theorems. The cumulative 267 source modules and 22 audit reports cover 2,041 distinct audited declarations. The reported dependencies are subsets of `propext`, `Classical.choice` and `Quot.sound`.

From the extracted `UltrametricPotentials` directory, with the supplied Lean toolchain and matching Mathlib version, run

```sh
lake update
lake build
lake env lean -DwarningAsError=true PlaneAudit.lean
lake env bash verification/replay.sh
```

The recorded run checked the archived E1 baseline, reused compiled files for unchanged modules, rebuilt the relevant dependencies and all additions, and reproduced the new audit in an isolated directory. The supplementary replay checks the combined project against the imported Lean and Mathlib environment. It excludes unsafe and partial entries. See `plane-audit-output.txt` and `verification/kernel-replay.txt`.

## Scope in Draft 8

This proves the triangulation step in the noncollinear case of Section 6.4. The fully collinear case uses the separate one-dimensional construction in the manuscript. The next outstanding claim for the planar case is that adjacencies across ineligible interior edges form a forest. The disk assembly, gluing and final extension arguments still require verification before Theorem 1.1 follows in this Lean project.
