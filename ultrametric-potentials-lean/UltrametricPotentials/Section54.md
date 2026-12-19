# Section 5.4 of Draft 3 · Shortening diagonal 02

**The perturbation on page 12 exists.** In a positively oriented strictly
convex polygon with at least four vertices, assume every nonconsecutive
lower bound is strict. For every sufficiently small positive $t$, there
is a strictly convex positive fan with

$$
d_t(0,2)^2=d_0(0,2)^2-t.
$$

Every boundary length and every other fan length is unchanged. The
diagonal lower bounds stay strict, and all lower bounds and boundary
caps still hold. The vertices and all intrinsic corner distances vary
continuously. The construction fixes every vertex except 1 and 2.

## Main theorem and assumptions

The namespace is `UltrametricPotentials.Moments.Perturb`. The final
index n is one less than the number of corners, so four or more means
$3\le n$. The following example checks the theorem for a polygon whose
original distances are given in Euclidean coordinates.

```lean
import FanCompetitor
open UltrametricPotentials UltrametricPotentials.Moments.Perturb

example {p : ℕ → Plane} {n : ℕ} {b cap : Moments.Table}
    (size : 3 ≤ n) (poly : PositivePolygon p n)
    (old : Within n b cap (lengths p)) (slack : Slack n b (lengths p)) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ →
      ∃ q, FanChange p n b cap (lengths p) t q ∧
        fanDist q n 0 2 ^ 2 < lengths p 0 2 ^ 2 :=
  section_5_4 size poly (fun _ _ _ _ => rfl) old slack
```

| Declaration | What Lean checks |
| --- | --- |
| `motion_interval` | A two-sided interval of continuous placements with all length identities, consistent orientation, and all inequalities. This part permits either orientation. |
| `PositivePolygon.fan_distance` | The intrinsic distance measured using walks in the positive fan is exactly the Euclidean corner distance. |
| `fan_path` | The path starts at the original placement. The vertex functions and intrinsic corner distances are continuous at every parameter in a common open interval. |
| `section_5_4` | Every sufficiently small positive decrease is realized by a feasible competitor. |
| `retriangulation` and `disk_perturbation` | In the indexed disk of Lemma 5.1, equilibrium and the diagonal stress law supply the orientation and the original distance table. |
| `no_slack_disk` and `active_diagonal` | The stress comparison and the minimum with tie-break rule out the case of strict diagonal bounds, assuming stationarity in that case. |

The predicates `Within` and `Slack` use ordinary lengths. Each unordered
pair $i<j$ has a prescribed lower bound $b_{ij}$. Only $j=i+1$ and
$(i,j)=(0,n)$ have a cap. The table may have repeated labels or zero
entries. The proof needs no ultrametric inequality at this step. All
sides can already be tight.

## 1. Rebuild the two triangles

[CircleRebuild.lean](CircleRebuild.lean) uses a base $A,B$ and prescribed
squared radii $r=|X-A|^2$, $s=|X-B|^2$. Put $u=B-A$, $m=|u|^2$,
$c=(m+r-s)/2$ and $\Delta=mr-c^2$. For $J(x,y)=(-y,x)$, set

$$
X=A+\frac{cu+\varepsilon\sqrt{\Delta}\,Ju}{m}.
$$

The sign $\varepsilon$ is the sign of the original oriented double
area of $A,B,X$. At the original radii, $\Delta$ equals the square of
that double area. Lean proves the two distance identities and exact
recovery of the original point. A nonzero original area gives both
$m>0$ and $\Delta>0$. [CircleContinuity.lean](CircleContinuity.lean)
proves persistence of these conditions and continuity of the chosen
branch, including when the base itself moves.

[TwoTriangles.lean](TwoTriangles.lean) performs the following operations.

1. Use base $p_0,p_3$. Change the squared distance to $p_0$ from
   $|p_2-p_0|^2$ to $|p_2-p_0|^2-t$, keeping the squared distance
   to $p_3$ unchanged. This constructs $q_2$.
2. Use base $p_0,q_2$ and the original squared lengths of 01 and 12
   to construct $q_1$.
3. Keep every other vertex fixed. In particular $q_0=p_0$ and
   $q_3=p_3$. This includes the four-vertex case, where 03 is a side.

[FanVariation.lean](FanVariation.lean) intersects finitely many
neighborhoods of zero. Each signed supporting-side test and each
diagonal slack inequality remains strict throughout one common interval.
The exact side identities preserve the lower bounds and caps even at
equality. The proof also handles the closing side from n back to 0.

## 2. Verify the intrinsic competitor

The draft allows all triangulations. The competitor uses the fan with
faces $(0,k,k+1)$ for $1\le k<n$. [FanWalk.lean](FanWalk.lean) uses the
walk definition in Section 5.1 of the paper. A point in a closed face
has nonnegative barycentric weights supported on its three corners and
summing to one. A common weight vector on an edge is shared by the
two incident faces. A step in one face costs its Euclidean developed
length. The infimum of the walk costs defines `fanDist`. This avoids
any assumption that a pair of points on unrelated faces may be
identified just because their projected coordinates agree.

The Euclidean triangle inequality bounds every walk cost from below.
[FanOrder.lean](FanOrder.lean) proves that every increasing triple of
corners has positive orientation. For $0<i<k<j$, the chord $ij$
therefore meets the open spoke $0k$. If successive intersections have
parameters $s,t$ on the chord and $u,v>0$ on the spokes $0k,0(k+1)$,
then, writing $A$ for signed double area,

$$
(t-s)A(p_0,p_i,p_j)=uvA(p_0,p_k,p_{k+1})>0.
$$

Thus the parameters increase. [FanIsometry.lean](FanIsometry.lean)
joins successive intersections in the corresponding closed faces.
These step lengths telescope to the full chord length. Spokes
themselves need only one step. Hence the lower bound is attained for
all pairs of corners, including repeated indices and reversed order.

[FanCompetitor.lean](FanCompetitor.lean) transports all constraints to
this intrinsic metric. It also proves continuity of the intrinsic
corner distances throughout the interval. All the quantities in
the minimization use only these corner distances.

## 3. Apply the minimum and the tie-break

[MinimumContradiction.lean](MinimumContradiction.lean) proves that
the original indexed disk under the stress hypotheses has the same
corner distances as its fan. Let $d$ be the original intrinsic table.
The predicate `Selected` requires the two consequences of the draft's
selection rule against every feasible positive fan with the same root.

* Its objective is at least $Q(d)$.
* At equal objective, its squared length of 02 is at least $d(0,2)^2$.

Take $t=\delta/2$ in the geometric theorem. Lemma 5.2 and the verified
variation identity give $Q(d_t)\le Q(d)$. The first condition forces
equality. The second then contradicts $d_t(0,2)^2=d(0,2)^2-t$.

The statement `active_diagonal` explicitly requires an indexed
positive disk, at least four vertices, positive weights, admissibility,
the selection rule above, and the following implication. If every
diagonal bound is strict, some side multipliers make the routed first
variation vanish for every displacement. From these inputs Lean produces
a nonconsecutive pair $i,j$ with $d(i,j)=b_{ij}$.

**Scope.** The geometric construction itself requires no equilibrium,
selection or stationarity. The final minimum argument uses the indicated
hypotheses. [Sections 5.2–5.3](Section53.md) derive stationarity from
a constrained local minimum. Constructing the original indexed disk
from raw gluing data and proving existence of a selected minimum
remain separate tasks. The metric result for a
fan concerns the full corner table. It does not assert an isometry on
all points of arbitrary presentations. Theorem 1.1 remains open in this
project.

## 4. Exact check on four vertices

[SquarePerturbation.lean](SquarePerturbation.lean) evaluates the formulas
on the counterclockwise unit square starting at $(0,0)$ with $p_1=(1,0)$.
At $t=10/13$ the new vertices are

$$
q_1=(12/13,-5/13),\qquad q_2=(12/13,8/13).
$$

The sides stay unit length. The two squared diagonals are $16/13$ and
$36/13$. Unit lower bounds hold strictly on both diagonals and unit
side caps hold at equality. With unit pair weights the energy is still
8. Lean verifies this particular step directly, so no numerical value
of the local interval radius is needed.

## Reproduction

Use [the build instructions](README.md) and run
`lake env lean PerturbationAudit.lean`.
[The audit](PerturbationAudit.lean) prints the central definitions,
theorem signatures and axiom dependencies of the 93 new theorems.
See `perturbation-audit-output.txt`. The four reports together cover
563 declarations.
