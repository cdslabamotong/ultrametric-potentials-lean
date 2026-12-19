# Draft 6, Section 5.2 · Admissibility after splitting

**Task C2 is verified in Lean 4.19.0.** Once the diagonal is an edge,
both subdisks inherit the prescribed lower bounds. If its length attains
the bound in the parent, it also does so in each subdisk. In fact each
inclusion preserves all intrinsic distances. No injectivity of the planar
development is required.

The results below are in `UltrametricPotentials.Moments.Flip`. For the
preceding construction see [Task C1](Section52C1.md). A parent with $N$
corners uses `Model n` with $n=N-1$. For the edge $ij$ set $r=j-i$.
The two pieces have last indices $r$ and $N-r$.

## Statement

Let $E$ be the occurrence-preserving inclusion of a subdisk $Y$ into the
material disk $Z$ after insertion. For a local corner $k$, let $a(k)$
be its index in $Z$. These indices run cyclically starting at $i$ on the
first piece and at $j$ on the second. For all points $x,y$ of $Y$,

$$
d_Z(E x,E y)=d_Y(x,y).
$$

If $Z_0$ is the disk before insertion, the corner table of $Z_0$ agrees
with that of $Z$ by Task B. In particular, for every local pair $k,l$,

$$
b_{a(k),a(l)}
\le d_{Z_0}(a(k),a(l))
= d_Z(a(k),a(l))
= d_Y(k,l).
$$

The first comparison is the admissibility assumption. The statement
about all points uses $Z$ as the parent. The comparison with $Z_0$ only
uses the named corners, so no identification of the two quotient types
is needed. Each closing side has length $d_Z(i,j)$. For a tight diagonal
this equals $b_{ij}$. Symmetry of the table gives the same bound in
the opposite direction.

## How the metric argument works

1. **From a child to the parent.** Every closed child triangle maps
   to its corresponding parent triangle, with the same development.
   A finite face walk therefore maps to a parent walk of identical
   length. Taking infima gives $d_Z(E x,E y)\le d_Y(x,y)$. This direction
   alone is sufficient for inheritance of lower bounds. See
   [Part.lift_walk and Part.distance_le](SubdiskWalk.lean).
2. **Excursions into the other piece.** Two points of the seam are in
   one closed face of the child and have the same distance in both
   spaces. Fix a child point $x$. For a parent walk from $E x$ to $z$
   of length $s$, the [return estimate](SeamShortcut.lean) maintains
   two conclusions. If $z=E u$, then $d_Y(x,u)\le s$. If $z$ is in the
   opposite piece, every child seam point $v$ satisfies
   $d_Y(x,v)\le s+d_Z(z,E v)$. A step in the opposite piece preserves
   the second bound by the triangle inequality. Upon return, take
   $z=E v$. A step inside the child uses its single-face distance.
   This induction also covers multiple returns and steps along the seam.
3. **Equality.** Applying the return estimate to arbitrarily short
   approximations to the parent distance proves the reverse inequality.
   [Division.left_isometry and Division.right_isometry](SubdiskIsometry.lean)
   combine the two bounds. The proof uses the material face partition.
   An intersection of developed images alone cannot permit a change of face.

For points on opposite sides there is also an attained minimum. Let
$L(t)$ and $R(t)$ be the local base points measured from vertex zero
of the left and right pieces. The opposite orientations give

$$
d_Z(E_L x,E_R y)
=\min_{0\le t\le1}\bigl(d_L(x,L(t))+d_R(R(1-t),y)\bigr).
$$

[Division.distance_formula](SeamDistance.lean) uses compactness of the
shared material segment and the existing separation lemma. The formula
supplies a direct distance comparison for the subsequent gluing argument.

## Two conventions for admissibility

The manuscript and the induction interface compare all corner pairs.
The compact selection predicate `Within` instead stores the inequalities
only for $i<j$ and adds upper bounds on boundary sides.

* [LowerTable](ArcBounds.lean) includes equal indices. The theorem
  `task_C2` uses this convention. The compact selection comparison for
  distinct indices needs symmetry when a cyclic arc passes through zero.
  It gives no information on the entries $b_{kk}$. The full input
  supplies $b_{kk}\le 0$ because self-distance is zero. In the manuscript
  those entries are zero. No assumption that different occurrences must
  have different labels is used.
* [Part.admissible](ArcCaps.lean) verifies the existing `Admissible`
  predicate on each piece. The original sides retain their caps in the
  increasing order required by `Within`. On the newly exposed side
  `arcCaps` uses the known tight length. The parent had no cap constraint
  on its internal diagonal. A stored entry at that index pair could even
  be zero.
* [ChildInput](InductionBounds.lean) records the smaller index bound,
  positivity, all lower bounds on the original symbols and the closing-side
  equality used by `Solution`. The lemma `ChildInput.apply_cases` checks
  the interface against `MetricCases` with an explicit induction hypothesis.

## Lean entry points

| Result | File |
|---|---|
| General lower bound and equality of both edge lengths, `task_C2` | [TightDivision.lean](TightDivision.lean) |
| Restriction of the original distance tables, `Insertion.original_tables` | [SelectedDivision.lean](SelectedDivision.lean) |
| Apply to a previously tight edge after insertion, `Insertion.task_C2` | [SelectedDivision.lean](SelectedDivision.lean) |
| Compact selection with its original hypotheses, `selected_C2` | [SelectedDivision.lean](SelectedDivision.lean) |
| Full bounds from an admissible input, `selected_from_input` | [SelectedDivision.lean](SelectedDivision.lean) |
| Both induction inputs, `selected_inputs` | [InductionBounds.lean](InductionBounds.lean) |
| Exact tests, `MetricCheck` | [AdmissibilityChecks.lean](AdmissibilityChecks.lean) |

## Examples and independent checks

In the four-corner test, the points are $(0,0),(1,-1),(1,0),(0,1)$.
Occurrences 1 and 3 share a label. Unequal labels have bound one.
The cut from 0 to 2 has length one in both triangles. The test assigns
zero to the unused parent cap for that diagonal and checks the new cap
of one in both pieces. The side from 3 to 0 retains its old cap.

For the pentagon of Figure 7 the missing edge from 1 to 4 is inserted
and then split. Both closing sides have length four. This example tests
the length identity independently of a choice of lower bounds.
For the overlapping fan of Figure 4 the cut from 0 to 5 leaves corners
1 and 5 in the first child. Their planar positions coincide and their
intrinsic distance is strictly positive.

The following statements are checked against the source build.

```lean
import AdmissibilityChecks
import SeamDistance
open UltrametricPotentials UltrametricPotentials.Moments
open Intrinsic Perturb Vary Collapse Present Reduce Realize Flip

example {n i j : ℕ} {M : Model n} (d : Division M i j)
    (x y : d.right.child.Space) :
    dist (d.right.embed x) (d.right.embed y) = dist x y :=
  d.right_isometry.dist_eq x y

example {n i j : ℕ} {M : Model n} {δ : Moments.Table}
    (d : Division M i j) (lower : LowerTable M δ)
    (tight : cornerDist M.pattern.faces n M.p i j = δ i j) :
    LowerTable d.left.child (alongArc n i δ) ∧
    cornerDist d.second.faces (n+1-(j-i)) d.right.child.p (n+1-(j-i)) 0 = δ i j := by
  obtain ⟨l,_,_,r⟩ := task_C2 d lower tight
  exact ⟨l,r⟩

example {n i j : ℕ} {M : Model n} (d : Division M i j)
    (x : d.left.child.Space) (y : d.right.child.Space) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, dist (d.left.embed x) (d.right.embed y) =
      d.acrossCost x y t := d.shortest_crossing x y
```

See [README.md](README.md) for setup. After building, run
`lake env lean AdmissibleAudit.lean` to reproduce the audit of all
81 new theorems. The saved report is `admissible-audit-output.txt`.

**Scope.** [Task C3](Section52C3.md) uses these conclusions to prove
agreement of the two maps on the common edge and to glue them with the
same Lipschitz bound. Theorems 3.1 and 1.1 remain proposed.
