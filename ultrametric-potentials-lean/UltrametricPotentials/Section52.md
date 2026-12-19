# Lemma 5.2 of Draft 3 · Sign of the stress form

For a strictly convex polygon with symmetric equilibrium stress and
nonnegative stress on every diagonal, Lean proves

$$
B_\sigma(z)=\sum_{i<j}\sigma_{ij}(z_i-z_j)^2\leq 0
\qquad\text{for every real vector }z.
$$

[The main statement](Lemma52.lean) matches Section 5.4 on page 12.
Both orientations are covered. The boundary coefficients have no sign
restriction. In particular, a zero diagonal weight is allowed.

## How to invoke the theorem

```lean
import Lemma52
open UltrametricPotentials UltrametricPotentials.Moments

example {p : ℕ → Plane} {n : ℕ} {σ : Moments.Table}
    (polygon : StrictPolygon p n) (e : Equilibrium p n σ)
    (diag : NonnegDiagonals n σ) (z : ℕ → ℝ) :
    (∑ ij ∈ pairs n, σ ij.1 ij.2 * (z ij.1 - z ij.2)^2) ≤ 0 :=
  lemma_5_2 polygon e diag z
```

The manuscript uses N vertices. The Lean index n is N−1, so indices run
from 0 through n. All sums ignore the values beyond this finite range.

| Formal input | Mathematical content |
| --- | --- |
| `StrictPolygon p n` | There are at least three vertices. Every directed side, including n to 0, has all other vertices strictly on the same side of its line, with one common orientation for the polygon. |
| `Equilibrium p n σ` | Symmetry and both coordinate rows of equation (5.3) at every vertex. |
| `NonnegDiagonals n σ` | For i < j, a sign is imposed only when j > i+1 and the pair differs from (0,n). |
| `pairs n` | The set of all pairs with 0 ≤ i < j ≤ n. Each appears once. |

## Proof checked in Lean

### 1. Turn equilibrium into a cancellation identity

Write

$$
P(x,y)=\sum_{i<j}\sigma_{ij}(x_j-x_i)(y_j-y_i).
$$

If $\sum_j\sigma_{ij}(x_j-x_i)=0$ at every vertex, then $P(x,y)=0$
for every test vector $y$. Multiply each row by $-y_i$ and fold
the two ordered terms of each pair together using symmetry. The two
coordinates of the polygon satisfy this equation, as does every affine
combination of them. [StressPairing.lean](StressPairing.lean) proves
this using the same equilibrium table as Lemma 5.1.

### 2. Construct the ordered coordinates

Let $A(a,b,c)=\det(b-a,c-a)$ and let $d$ give the common orientation.
[FanCoordinates.lean](FanCoordinates.lean) constructs the coordinates
directly from the two edges incident at 0. Put

$$
L_i=dA(p_0,p_1,p_i),\quad R_i=dA(p_n,p_0,p_i),\quad
s_i=L_i+R_i,\quad t_i=L_i/s_i\quad(i>0).
$$

Here $s_0=L_0=0$ and $s_i>0$ for every $i>0$. Both $s$ and $L$ are
balanced. The determinant identity

$$
s_iL_{i+1}-L_i s_{i+1}
=\big[dA(p_0,p_1,p_n)\big]\big[dA(p_0,p_i,p_{i+1})\big]>0
$$

gives $t_1<\cdots<t_n$. Thus the coordinate construction works for
either orientation. In fact, `SupportingFan.stress_nonpos` only needs
the two strict supporting sides at 0 and the consistently oriented
triangles of the fan at 0.

### 3. Remove the root and prove the cut sums

For $i>0$ put $u_i=(z_i-z_0)/s_i$ and set $W_{ij}=\sigma_{ij}s_i s_j$.
At index zero Lean uses total division, with $0/0=0$. The identity
$s_i u_i=z_i-z_0$ still holds there, and $W_{0j}=0$. Expanding squares
gives

$$
B_\sigma(z) = \sum_{i<j} W_{ij}(u_j-u_i)^2 + P(s,su^2).
$$

The last term vanishes. This accounts for every original term involving
vertex zero. For every test vector $v$, another expansion gives

$$
\sum_{i<j}W_{ij}(t_j-t_i)(v_j-v_i)
=P(L,sv)-P(s,Lv)=0.
$$

The choice $v_i=\mathbf{1}_{i>k}$ gives the exact cut identity of the
draft, proved as `StressFrame.cut_sum`. A second choice of $v$ below
handles all the cuts at once. See [StressCertificate.lean](StressCertificate.lean).

### 4. Establish the weighted Cauchy inequality and its equality case

Let $V$ be any cumulative sum with increments
$V_{k+1}-V_k=(u_{k+1}-u_k)^2/(t_{k+1}-t_k)$ for $k\geq 1$. For any
real $b$, the potential $F_k=V_k-2bu_k+b^2t_k$ is nondecreasing since

$$
F_{k+1}-F_k=\frac{((u_{k+1}-u_k)-b(t_{k+1}-t_k))^2}{t_{k+1}-t_k}.
$$

Choose $b=(u_j-u_i)/(t_j-t_i)$. Then

$$
D_{ij}=(t_j-t_i)(V_j-V_i)-(u_j-u_i)^2
=(t_j-t_i)(F_j-F_i)\geq 0\qquad(1\leq i<j).
$$

Adjacent pairs have $D_{i,i+1}=0$. If $D_{ij}=0$ the potential is
constant on the whole interval and $u_k=a+bt_k$ there.
[SlopeEnergy.lean](SlopeEnergy.lean) proves both statements.

### 5. Obtain an exact sum of nonnegative terms

Use $v=V$ in the cancellation identity. The result is

$$
\boxed{-B_\sigma(z)=\sum_{1\leq i<j\leq n}W_{ij}D_{ij}.}
$$

Lean's `StressFrame.deficit_identity` keeps the zero terms at index 0.
For nonadjacent pairs with $i>0$, the weight is nonnegative. Adjacent
pairs contribute exactly zero even when their stress is negative.
Hence every summand is nonnegative, which proves Lemma 5.2.

## An additional equality theorem

For $n\geq 3$ assume just one strict sign, $\sigma_{1n}>0$, in addition
to the hypotheses of the lemma. This is the diagonal joining the two
neighbors of vertex 0. Then `stress_zero_iff_affine` proves

$$
B_\sigma(z)=0\quad\Longleftrightarrow\quad
z_i=A(p_i)_x+B(p_i)_y+C\quad\text{for all }i
$$

for some real $A,B,C$. Indeed $D_{1n}=0$ forces $u_i=a+bt_i$ on the
whole range from 1 to n. Thus $z_i=z_0+a s_i+bL_i$, including the root.
The converse follows by equilibrium. For a triangle the same equivalence
holds without a strict stress assumption. For more vertices the extra
condition matters, as the zero stress annihilates every vector.

## Connecting the two lemmas

[SpokeOrder.lean](SpokeOrder.lean) takes the strict determinant signs
proved in the course of Lemma 5.1 and uses a four-ray determinant
identity to order every pair of incident spokes. It changes the root
using the cyclic renumbering already proved in Section 5.3.

[FanConvexity.lean](FanConvexity.lean) uses induction on each interval
edge lr. For l < i < r, it proves positivity of the triangle lir together
with two assertions comparing i to spokes at l and r outside that interval.
When the interval splits, the vertex in one child lies inside a positive
sector at the opposite endpoint. Linear tests which are positive on both
bounding rays are positive inside. This transfers all three assertions
to the parent. Taking lr to be each boundary edge proves the strict
supporting-side property. In particular, `disk_stress_nonpos` uses
exactly the indexed disk and stress hypotheses of Lemma 5.1. It requires
no additional assumption of convexity or injectivity of the development.

[StraightDiagonals.lean](StraightDiagonals.lean) proves that if the four
sides and one diagonal of a convex quadrilateral realize their Euclidean
lengths, so does the other diagonal. The proof applies CAT(0) comparison
at their projected intersection on the known diagonal. The resulting
two upper bounds add to the Euclidean length of the second diagonal.
Development gives the reverse bound.

[ConvexRoutes.lean](ConvexRoutes.lean) applies that fact recursively
to connect every corner pair. An intermediate marked corner would lie
on an open straight segment between other vertices, which the strict
supporting sides exclude. [RoutedVariation.lean](RoutedVariation.lean)
then shows that a route has only its own pair as a piece, whence
$\tau_{ij}=w_{ij}$ and the stress equals the original weight on diagonals.

## The energy comparison and its limit

[StressVariation.lean](StressVariation.lean) proves that whenever $q$
has the same side lengths as $p$ and $w$ agrees with the stress on
diagonals, the weighted sum of squared distances satisfies

$$
Q_w(q)-Q_w(p)=B_\sigma((q-p)_x)+B_\sigma((q-p)_y)\leq0 .
$$

The two linear terms vanish by equilibrium. The new placement does not
need to be convex for this algebraic comparison. For the route formula,
`routed_energy_le` starts with positive weights and stationarity and
compares the planar energy at $q$ to the intrinsic energy of the input
disk. Applying this to a second disk requires its relevant distances to
agree with those of its planar placement.

[StressSquare.lean](StressSquare.lean) checks the unit square with
diagonal stresses +1 and side stresses −1. For every vector the stress
form equals $-(z_0-z_1+z_2-z_3)^2$.
[RhombusCheck.lean](RhombusCheck.lean) compares it to the rhombus with
corners $(0,0),(1,0),(8/13,12/13),(-5/13,12/13)$. Each side stays
of length one. With unit weights on every pair, the energy stays at 8.

| Placement | Squared length of 02 | Squared length of 13 |
| --- | --- | --- |
| Square | 2 | 2 |
| Rhombus | 16/13 | 36/13 |

Both diagonals remain longer than a side. The shorter 02 at equal energy
shows why the sign alone cannot replace the manuscript's tie-break.
This example concerns the comparison inequality. It makes no claim that
the square is the selected minimizer of a particular admissible family.

The theorem `no_shorter_diagonal` derives the contradiction **given**
a competitor that shortens 02, the minimum inequality and the tie-break.
The [Section 5.4 proof](Section54.md) constructs the required feasible
competitor. [Sections 5.2–5.3](Section53.md) derive stationarity from
local comparison. Constructing the input disk from raw gluing data and
proving existence of the minimizer remain separate tasks. The disk
theorem and Theorem 1.1 remain open in this Lean project.

## Reproduction

See [README.md](README.md) for the build commands. [StressAudit.lean](StressAudit.lean)
prints the assumptions and signatures and audits all 80 new theorems.
The report is in `stress-audit-output.txt`. Together with the previous
two reports this covers 470 declarations through Lemma 5.2 in Lean 4.19.0 and
Mathlib v4.19.0.
