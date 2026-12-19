# Draft 6, Section 5.2 · Division along an inserted diagonal

**Task C1 is verified in Lean 4.19.0.** The theorem [task_C1](SplitDiagonal.lean)
applies to any positive numbered disk and any internal edge in its triangulation.
[Insertion.divide](SplitDiagonal.lean) applies it to the output of Task B.
The selected-minimum case is [selected_split](SplitDiagonal.lean).

## Statement and indexing

Write $N$ for the number of corner occurrences and $n=N-1$ for the last
index, the parameter of Lean's `Pattern n`. Let $0\le i<j\le n$ have
$i+1<j$ and $i>0$ or $j<n$, so the edge is neither consecutive nor the
closing side. Assume a triangle of the given pattern contains both indices.
Put $r=j-i$.

The two smaller positive presentations have $r+1$ and $N-r+1$ corners.
The range $2\le r\le N-2$ gives at least three and strictly fewer than
$N$ corners in each. Their boundary words, with the closing step implicit,
are

$$
(i,i+1,\ldots,j),\qquad(j,j+1,\ldots,n,0,\ldots,i).
$$

The second word goes directly from $n$ to $0$, including the case $j=n$.
The two new closing sides are $j\to i$ and $i\to j$.
The statement allows arbitrary repeated external labels and coincident
developed positions. It requires no ultrametric, tightness or admissibility.

## Reading the proof

| Claim | Lean entry point |
|---|---|
| Rotate the original word and split it at the unique second endpoint | [arc_rotation, split_at_unique](SplitRim.lean) |
| Expose a given edge by changing the cut and number both pieces | [InnerEdge.expose, cut_words, split_edge](SplitCode.lean) |
| Recover the original face set as a disjoint union | [Decomposition.cover, Decomposition.disjoint](SplitFaces.lean) |
| Recover all directed sides in cyclic order, even after relabeling | [Decomposition.boundary, Decomposition.closing](SplitBoundary.lean) |
| Extend coordinates by zero and recover them by restriction | [Piece.spread_domain, Piece.gather_domain](SplitCoordinates.lean) |
| Identify each quotient homeomorphically with its closed image | [Part.homeo, Part.homeo_val, Part.on_tile](SplitRegions.lean) |
| Identify the intersection point by point | [Decomposition.intersection, Decomposition.seam_iff](SplitSeam.lean) |
| Obtain the two subdisks and their recutting witness | [Division, task_C1, Insertion.divide, selected_split](SplitDiagonal.lean) |
| Check boundary exclusions and three examples | [SplitCheck](SplitExamples.lean) |

All entries belong to `UltrametricPotentials.Moments.Flip`. The
`Division` structure carries both local patterns and the original recursive
code. Its `cut` uses only swaps and cyclic turns. Neither operation changes
a face. The two local face lists, after reinserting their original indices,
cover the parent list. A face common to both would have to be supported on
just $i,j$, whereas every triangle has three different occurrences.

The argument identifies a point by its barycentric coordinates on the
abstract disk. For a piece with initial index $a$, the local corner $k$
maps to $(a+k)\bmod N$. Extending a local coordinate vector by zero gives
a parent point. Restriction gives the inverse on the image. These operations
respect vertices and development on every face. The embedding is continuous,
and compactness of the local disk gives a homeomorphism onto its image.

The images cover the disk and intersect exactly in the material edge
$\{i,j\}$. For local points $x,y$, their images coincide if and only if
for some $t\in[0,1]$ they are the two local base points at $t$ and $1-t$,
respectively, each measured from its local vertex zero. This reversal
matters when comparing the two boundary traces.

## Checks

* The smallest case cuts a four-corner fan into two single triangles.
  The tests exclude consecutive sides and the closing side.
* In the pentagon of Draft 6, Figure 7, $1,4$ is initially missing.
  Insertion followed by division gives the words $(1,2,3,4)$ and $(4,0,1)$.
  Lean checks their directed side lists including the two closing sides.
* In the seven-corner fan of Figure 4, the first and fifth triangles have
  identical planar images. Cutting on $0,3$ places those triangles on
  opposite sides, with just the common material edge in the intersection.

## Using the result

The following examples can be checked after building the project.

```lean
import SplitExamples
open UltrametricPotentials UltrametricPotentials.Moments
open Intrinsic Perturb Vary Collapse Present Reduce Realize Flip

example {n i j : ℕ} {M : Model n} {H : Pattern n} (g : Insertion M i j H)
    (gap : i+1 < j) (jn : j ≤ n) (off : 0 < i ∨ j < n) :
    ∃ d : Division g.result i j,
      Disjoint (onArc n i d.first.faces) (onArc n j d.second.faces) := by
  obtain ⟨d⟩ := g.divide gap jn off
  exact ⟨d,d.partition.2⟩

example {n i j : ℕ} {M : Model n} (d : Division M i j) :
    Set.range d.left.embed ∩ Set.range d.right.embed = M.tile {i,j} :=
  d.regions.2.2.2

example {n i j : ℕ} {M : Model n} (d : Division M i j)
    (x : d.left.child.Space) (y : d.right.child.Space)
    (h : d.left.embed x = d.right.embed y) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, x = d.left.child.put (edgePoint 0 (j-i) t) ∧
      y = d.right.child.put (edgePoint 0 (n+1-(j-i)) (1-t)) :=
  (d.seam x y).mp h
```

Run `lake env lean SplitAudit.lean` for the key signatures and axiom
dependencies of all 81 new theorems. The saved report is
`split-audit-output.txt`. See [README.md](README.md) for setup.

## Scope of this verification

[Task C2](Section52C2.md) establishes the metric comparisons and
tightness of the two closing sides. [Task C3](Section52C3.md) proves
agreement and gluing of the two supplied solutions. Theorems 3.1 and
1.1 remain proposed.
