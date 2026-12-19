# Draft 5, Section 5.2 · Inserting a visible diagonal

**Task B is verified in Lean 4.19.0.** In any positive numbered presentation, a missing visible diagonal has a downward bend that permits a strictly improving flip. Repeating the argument at a reachable minimum proves that the diagonal can be inserted. The proof allows different material faces to overlap in the plane.

| Result | Lean entry point |
|---|---|
| Ordered list of actual crossings | [Missing.ordered](ChordCrossings.lean) |
| First maximum and the two incident faces | [Missing.peak](VisibleBend.lean) |
| Convex flip preserving all material distances | [task_B_realized](VisibleBend.lean) |
| Same flip exposed by changes of cut | [task_B and task_B_disk](VisibleFlip.lean) |
| Finite insertion and preservation of trace feasibility | [insert_visible and Insertion.traces](InsertVisible.lean) |
| Tight edge in the positive branch of selection | [selected_insertion](InsertVisible.lean) |
| Exact example with two equal maxima | [Pentagon.first_bend](BendPentagon.lean) |

All names above belong to the namespace `UltrametricPotentials.Moments.Flip`. The [Task A guide](Section52Flip.md) gives the local algebra and the metric argument for one replacement.

## Statement

Take a recursive triangulation of the cyclically ordered occurrences $0,\ldots,n$ with a placement $p$ such that every increasing face triple has strictly positive signed area. Use its intrinsic walk quotient $X$, development $D$ and marked corners $v_k$. Fix $i<j\le n$. A visible diagonal has a straight intrinsic geodesic and its open part avoids the intrinsic boundary. A missing diagonal means that no original triangle contains both indices.

Write $I=p_i$, $J=p_j$ and $[ABC]=\det(B-A,C-A)$. Assign each vertex $P$ the weight $w(P)=|[IJP]|$. The whole-disk potential uses ordinary area,

$$
\Phi(T)=\sum_{ABC\in T}\frac{|[ABC]|}{2}\bigl(w(A)+w(B)+w(C)\bigr).
$$

**One step.** If the diagonal is missing, there are two material faces $ABC,ADB$ that the chord traverses successively. They form a strictly convex quadrilateral. After changes of the distinguished cut alone, the replacement $AB\mapsto CD$ strictly decreases $\Phi$. The local replacement preserves the intrinsic walk distance between any two points of the original material space.

**Insertion.** There is a positive triangulation on the same numbered occurrences, with the same placement, containing $ij$. A finite chain of improving flips and changes of cut connects the two triangulations. All marked distances agree. For every metric target, constant and predicate on the full boundary traces, feasibility is equivalent in the two numbered presentations. An already present edge is allowed in this statement.

## Why a downward bend exists

**1. Work on the material disk.** Let $\gamma(t)$ be its constant-speed geodesic from $v_i$ to $v_j$. Its development is $X_t=(1-t)I+tJ$. A crossing time is an interior time at which $\gamma(t)$ belongs to two distinct closed faces in $X$. Intersections of unrelated planar images never enter this definition.

The [propagation argument](ChordTiles.lean) rules out a subtle degeneracy. Suppose a crossed edge $AB$ lay on the line $IJ$. Color the faces containing both of its endpoints. In a colored face the opposite barycentric coordinate is proportional to the signed area relative to $AB$. That area vanishes along the chord, so each visited point of a colored face lies on the material edge. An unmarked point of the edge has both endpoint indices in its support. Every incident face therefore has the same color. By connectedness of the open parameter interval and closedness of the finite face cover, the colored faces cover the closed interval. Both endpoints would lie on the same edge, contrary to absence.

**2. Order the crossings.** Two distinct unmarked common points of the same pair of faces would give two zeros of the affine function $t\mapsto [ABX_t]$. This would put the chord on the edge line, which step 1 excludes. Each pair contributes at most one time. A crossing exists because no face contains both endpoints. Color faces by whether they contain $v_i$ and apply connectedness. Add $0,1$ to the finite crossing set and sort it. In an open gap a face cannot change, and closedness includes both ends of the gap. See [ChordCrossings](ChordCrossings.lean).

**3. Use a single height on the disk.** Let $\lambda_k$ be the material barycentric coordinates. Define the height along the chord by

$$
H(t)=\sum_{k=0}^n \lambda_k(\gamma(t))\,|[IJp_k]|.
$$

On each face this is precisely the affine interpolant evaluated at $X_t$, including shared sides. Both endpoint values are zero. At a crossing the point lies strictly between the two edge endpoints. Its height is a strict convex combination of two nonnegative weights. Those weights cannot both vanish by step 1. Thus every interior crossing has positive height. See [ChordHeight](ChordHeight.lean).

**4. Choose the earliest maximum.** Take the first maximizing time $t$ on the finite list, and its predecessor $s$ and successor $u$. Positivity forces $0<t<1$. Then

$$
\frac{H(t)-H(s)}{t-s}>0\ \ge\
\frac{H(u)-H(t)}{u-t}.
$$

The two gaps cannot lie in the same face, since a single affine interpolant has constant slope. Orient their common edge so that the incoming triangle is $ABC$ and the outgoing triangle is $ADB$, with both signed areas positive. The outgoing point lies strictly on the $D$ side. Equality would make the two affine extensions agree there and force a continued rise. The [downward-bend theorem](VisibleBend.lean) now supplies all the inputs of Task A. Ties after the first maximum cause no problem.

**5. Expose the actual pair.** In the recursive disk the cut can move by swaps and cyclic turns. [FaceRecut](FaceRecut.lean) proves that these operations preserve the face sets and the exact potential. They can place any requested oriented face at the root. The cyclic boundary word contains no repeated occurrence. A triangle in a rooted subpolygon containing both base endpoints is therefore its root triangle. [ExposePair](ExposePair.lean) uses this to show that the second prescribed face really is the opposite root. The proof uses distinct occurrence labels even when their developed positions coincide.

## From a decreasing move to insertion

Fix the finite alphabet of $n+1$ corner occurrences and the target line $IJ$. The set of reachable recursive disks has fixed size and is finite. Choose one minimizing $\Phi$ and [return the cut to the original closing side](RestoreNumbering.lean). This restores the original linear numbering without changing the minimum.

To compare the two quotient spaces, use each disk's projection into its own intrinsic metric space as a unit Lipschitz witness. Feasibility of boundary data transfers along the route in either direction. The two resulting inequalities give equality of all corner distances. Thus the test for an intervening marked corner, which is a triangle equality involving three of these distances, is unchanged. For nonboundary pairs the earlier [visibility criterion](VisibleChord.lean) equates absence of such a corner with visibility. See [FlipVisibility](FlipVisibility.lean).

If the requested edge were missing at the minimum, [Task B](VisibleFlip.lean) would produce a reachable disk with strictly smaller potential. Hence the edge is present. The argument proves existence of a finite route. It supplies no complexity bound or executable search algorithm.

The [application to a selected presentation](InsertVisible.lean) assumes a positive selected minimum, at least four occurrences, positive objective weights and ultrametric bounds. The earlier visibility theorem then yields an interior tight pair. Its inserted edge has developed length and intrinsic distance both equal to the required bound.

## An exact flat maximum

Use a fan at vertex $0$ with the five vertices

$$
(0,-1),\quad(2,0),\quad(1,1),\quad(-1,1),\quad(-2,0).
$$

For the missing diagonal $1\,4$ the only crossings are $3/8$ and $5/8$. The height is exactly $4$ on the entire interval between them. At the first crossing, the incoming slope is $32/3$ and the outgoing slope is zero. The [Lean example](BendPentagon.lean) proves visibility, absence, the two exact crossing times, the constant height, a bend at the first crossing and the existence of an insertion.

## Scope and reproduction

The next manuscript step is to split at the inserted tight edge, check the hypotheses of the two smaller problems, and paste the resulting extensions along the common prescribed trace. This verification does not establish the full simultaneous extension theorem. It does not change the manuscript PDF.

Follow [README.md](README.md) and run `lake env lean BendAudit.lean` for signatures and the axiom audit of all 79 new theorems. The recorded report is `bend-audit-output.txt`. The following examples were checked separately.

```lean
import BendPentagon
open UltrametricPotentials UltrametricPotentials.Moments
open Intrinsic Present Realize Flip

example {n i j : ℕ} {M : Model n} (h : Missing M i j) :
    ∃ a b c d s t u, BendAt M i j a b c d s t u := by
  obtain ⟨a,b,c,d,s,t,u,g,_⟩ := h.peak
  exact ⟨a,b,c,d,s,t,u,g⟩

example {n i j : ℕ} {M : Model n} (ij : i < j) (jn : j ≤ n)
    (v : VisibleDiagonal M.dev M.marks M.mark n i j) :
    ∃ H : Pattern n, StrictFaces H.faces M.p ∧ Link H.faces i j ∧
      Perturb.SameTable n (Collapse.cornerDist M.pattern.faces n M.p)
        (Collapse.cornerDist H.faces n M.p) := by
  obtain ⟨H,g⟩ := insert_visible (M:=M) ij jn v
  exact ⟨H,g.positive,g.edge,g.same⟩

example : ∃ a b c d, BendAt Pentagon.disk 1 4 a b c d 0 (3/8) (5/8) :=
  Pentagon.first_bend
```
