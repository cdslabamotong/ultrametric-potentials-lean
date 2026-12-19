# From the convex hull to the plane by nearest-point projection

**Draft 8, Section 6.4 · Task E6 · Lean 4.19.0 · Version 0.26.0**

**Lean now proves the noncollinear case of Theorem 1.1 on the entire plane.** For a finite injective family of sites containing a noncollinear triple, `Hull.noncollinear_plane` supplies a bottleneck table and one map satisfying the original `IsExtension` specification. It requires no additional projection or triangulation hypothesis.

The projection result itself holds for every nonempty finite family of sites, including collinear configurations and repeated sites. The statement of Theorem 1.1 still requires distinct sites. The remaining task is to construct the probability map on the hull when all the sites are collinear.

## Main theorems

All names below are relative to `UltrametricPotentials.Hull`.

| Declaration | Verified result |
|---|---|
| `nearest_unique` | Every point has exactly one nearest point in a nonempty compact convex subset of the plane. |
| `Nearest.firm` | The squared distances of the projections and of the residual vectors sum to at most the squared distance of the inputs. |
| `task_E6` | For $n>0$, the hull has a unique nearest-point projection, and that map satisfies the E5 retraction contract. |
| `project_eq_iff` | A candidate is the projection iff it belongs to the hull and a normal inequality holds at every site. |
| `OnHull.via_projection` | Composing any valid hull map with the projection gives a full-plane solution that agrees with that map on the hull. |
| `noncollinear_plane` | The original full-plane extension conclusion follows from injectivity and one noncollinear triple. |
| `noncollinear_with_table` | The conclusion also holds for any given table satisfying the bottleneck specification. |
| `theorem11_iff_collinear_hull` | The original `Theorem11` proposition is equivalent to the remaining `CollinearHull` goal. |

The uniqueness assertion concerns the nearest-point projection. No uniqueness of probability-coordinate extensions is asserted.

## Lean examples

```lean
import ProjectionExtension
open UltrametricPotentials UltrametricPotentials.Hull
open UltrametricPotentials.Delaunay

variable {n : ℕ} {p : Sites n}

example (p : Sites n) (hn : 0 < n) :
    ∃! R : Plane → Plane, Projects (region p) R ∧ Retraction p R :=
  task_E6 p hn

example (p : Sites n) (hn : 0 < n) (x y : Plane) :
    euclidean (projectHull p hn x) (projectHull p hn y) ≤ euclidean x y :=
  project_distance p hn x y

example (hp : Function.Injective p) (sp : Spans p) :
    ∃ b, IsBottleneck p b ∧ ∃ φ, IsExtension p b φ :=
  noncollinear_plane hp sp

example : Theorem11 ↔ CollinearHull :=
  theorem11_iff_collinear_hull
```

## Proof

### 1. Attainment and uniqueness

Let $H$ be the convex hull of the finite family $p$. Mathlib's `Set.Finite.isCompact_convexHull` supplies compactness. For $n>0$ the hull contains a site. For any $x$, the continuous function
$$q_x(z)=(x_1-z_1)^2+(x_2-z_2)^2$$
therefore attains a minimum at a point $a\in H$.

For $z\in H$ and $0<t<1$, convexity puts $a+t(z-a)$ in $H$. The change in the objective is
$$
q_x(a+t(z-a))-q_x(a)
=t\left[-2\langle x-a,z-a\rangle+t\|z-a\|_2^2\right].
$$
If $\langle x-a,z-a\rangle>0$, this change is strictly negative for sufficiently small positive $t$, contradicting minimality. Expanding $q_x(z)$ now gives
$$
\|x-a\|_2^2+\|a-z\|_2^2\leq \|x-z\|_2^2.
$$
For a second minimizer $z$, this forces $z=a$. Denote the unique minimizer by $P(x)$. For $x\in H$ the minimum is zero and $P(x)=x$.

The converse normal criterion follows by the same expansion. Because $z\mapsto\langle x-a,z-a\rangle$ is affine, it suffices to check the inequality at the original sites. This finite test is useful for verifying explicit projection examples.

### 2. Nonexpansion in Euclidean distance

Set $a=P(x)$ and $c=P(y)$. Apply the normal inequality for $x$ at $c$ and the inequality for $y$ at $a$. Expanding the squared distances and adding gives
$$
\|a-c\|_2^2+\|(x-a)-(y-c)\|_2^2\leq\|x-y\|_2^2.
$$
The second term is nonnegative. This proves both the squared inequality used by `Retraction.short` and the ordinary length estimate $\|P(x)-P(y)\|_2\leq\|x-y\|_2$. Lean also checks continuity, idempotence and that the range of $P$ equals $H$.

### 3. Transfer all coordinates together

Given the E5 map $\phi$ on $H$, set $\Phi(x)=\phi(P(x))$. Every site and every point of every segment between sites belongs to $H$, so the composition preserves every prescribed affine trace. Nonnegativity and unit total mass follow because $P(x)$ always belongs to $H$. For every cut $D$, the same map satisfies
$$
3\big(F_D^\Phi(x)-F_D^\Phi(y)\big)^2
\leq 4\|P(x)-P(y)\|_2^2
\leq 4\|x-y\|_2^2 .
$$
The E5 coordinate modulus transfers with the same radius. These are precisely the requirements in `Theorem11.lean`, with the map chosen before the cut, point and segment quantifiers.

## Geometric checks

- **Repeated sites.** A constant family has constant projection, even with just one site.
- **Square.** On the unit square, $(1/2,-2)$ projects to $(1/2,0)$ and $(2,3)$ projects to $(1,1)$. One full-plane extension takes the value $(e_0+e_1)/2$ at the first exterior point.
- **Sloped segment.** On the segment from $(0,0)$ to $(2,1)$, the projection of $(1,1)$ is $(6/5,3/5)$. Compared with the fixed origin, the squared Euclidean distance decreases from $2$ to $9/5$, while the maximum coordinate distance increases from $1$ to $6/5$. The theorem `product_counterexample` checks both inequalities. This explains why the proof uses `distSq` for nonexpansion and uses Lean's product metric only for topology.

## Exact remaining goal

For distinct sites with no noncollinear triple, construct an `OnHull` map for the specified bottleneck table. This includes the two-site case. E6 already supplies the projection for these sites. The reverse implication in the equivalence follows by restricting a full-plane solution to the hull and using the existence of a maximizing cut. Thus the collinear hull construction is sufficient to finish Theorem 1.1 and is itself a consequence of that theorem.

## Reproducing the verification

| File | Contents |
|---|---|
| `ProjectionMinimum.lean` | Existence, normal inequality and uniqueness |
| `ProjectionFirm.lean` | Two-point estimate, metric comparison and continuity |
| `HullProjection.lean` | Finite hull, site test and Task E6 |
| `ProjectionExtension.lean` | Plane extension and exact reduction to the collinear hull |
| `ProjectionChecks.lean`, `ProjectionAudit.lean` | Geometric checks, printed statements and dependencies |

The release adds five source modules and audits 49 new declarations, including 44 theorems. The cumulative project contains 301 source modules and 26 reports covering 2,338 distinct audited declarations. The reported dependencies are subsets of `propext`, `Classical.choice` and `Quot.sound`.

The isolated run compared all E5 sources and audit modules against the archived and previously checked baseline. It reused compiled dependencies and rebuilt ten relevant earlier modules and the five new modules. The two executions of `ProjectionAudit.lean` reproduced the same report. The supplementary kernel replay checks project constants against imported Lean and Mathlib declarations, excluding unsafe or partial entries. See `projection-audit-output.txt` and `verification/kernel-replay.txt`.

Run the following from the extracted `UltrametricPotentials` directory with the pinned versions.

```sh
lake update
lake build
lake env lean -DwarningAsError=true ProjectionAudit.lean
lake env bash verification/replay.sh
```
