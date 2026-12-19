# Gluing the intrinsic disk maps on the convex hull

**Draft 8, Section 6.4 · Task E5 · Lean 4.19.0 · Version 0.25.0**

For distinct planar sites containing a noncollinear triple, Lean proves the simultaneous extension theorem **on their closed convex hull**. There is a single continuous probability map with the prescribed site values and affine traces on every eligible segment. Its signed potentials satisfy the bound $2/\sqrt{3}$ for all pairs of points in the hull.

The stronger compatibility statement applies to **any** choice of one E4 disk and one valid disk map per component of the retained dual forest. Whenever two points of these disks have the same planar development, their probability vectors agree. This includes points of a single disk with different intrinsic representatives.

## Exact scope

Write $H=\operatorname{conv}\{p_i\}$ and let $b$ be the bottleneck table. For one field $\phi$, the assertions on $H$ are

$$
\begin{aligned}
&\phi_i(x)\ge 0,\qquad \sum_i \phi_i(x)=1,\qquad \phi(p_i)=e_i,\\
&\phi((1-t)p_i+tp_j)=(1-t)e_i+te_j
  &&\text{for every eligible }ij,\quad 0\le t\le1,\\
&\|\phi(x)-\phi(y)\|_{\mathrm{cut},b}
     \le \frac{2}{\sqrt{3}}\,\lVert x-y\rVert_2
  &&\text{for all }x,y\in H.
\end{aligned}
$$

In Lean the field has type `Coordinates n`, a function on the plane. `Hull.OnHull` restricts the probability and distance requirements to $H$. The helper `Family.paste` uses zero outside the covered triangles. The proof makes no extension claim for those auxiliary values.

| Declaration in `UltrametricPotentials.Hull` | What it establishes |
|---|---|
| `Family.agree` | Equality of the two face maps on the entire closed intersection of any pair of triangles. |
| `Family.compatible` | Equality at any two disk points with the same development, in the same or different components. |
| `Family.glue` | Every fixed family determines a map on the hull, unique there among maps agreeing with that family. |
| `task_E5` | Given the E2 triangulation, injectivity, a bottleneck table and retention of eligible edges, the family and the glued map exist. |
| `noncollinear_hull` | From the sites alone, supplies the table and a continuous hull map satisfying all the cut inequalities in the units of Theorem 1.1. |
| `OnHull.extend` | A nonexpanding retraction onto $H$, when supplied, converts the hull result into the original `IsExtension`. |

Uniqueness is relative to the chosen disk maps. Different admissible families can have different values in triangle interiors.

## Lean examples

```lean
import HullGluing
open UltrametricPotentials UltrametricPotentials.Delaunay
open UltrametricPotentials.Hull
open scoped Classical

variable {n : ℕ} {p : Sites n} {b : Table n}
variable {F : Finset (Set (Fin n))}

example (a : Family p b F) (hb : IsBottleneck p b)
    (u : Triangulates p F) (keep : Retains F p b) :
    ∃ φ, Glues a φ ∧ OnHull p b φ ∧
      ∀ ψ, Glues a ψ → Set.EqOn φ ψ (region p) :=
  a.glue hb u keep

example (hp : Function.Injective p) (sp : Spans p) :
    ∃ b, IsBottleneck p b ∧ ∃ φ, OnHull p b φ ∧ ContinuousOn φ (region p) ∧
      ∀ (D : Cut n) (x : Plane), x ∈ region p → ∀ y ∈ region p,
        3 * (potential b φ D x - potential b φ D y)^2 ≤ 4 * distSq x y :=
  noncollinear_hull hp sp
```

## Proof

### 1. Read each disk map on its closed triangles

E4 gives a unique numbered triangle for each original face of its component. Each point $x$ of that closed planar triangle has a lift to the corresponding barycentric simplex. Two lifts of the same $x$ in that face have quotient distance zero by the same-face distance formula. Hence their probability vectors agree. For arbitrary $x,y$ in that face, the formula gives exactly their Euclidean distance. The intrinsic bound thus gives a planar bound with the original constant on each triangle.

### 2. Check all contacts

The E2 intersection theorem identifies the intersection of two closed triangles with the convex hull of their common sites. For distinct triangles, either they have no contact, meet at one vertex, or have a common side. The construction handles every contact as follows.

- **Vertex.** Every occurrence of site $i$ receives the same unit vector $e_i$.
- **Ineligible interior edge.** The E3 graph puts both faces in one component. By E4, their numbered simplices contain the same abstract edge. Reading the same barycentric point in that disk gives the same value. No affine trace is imposed on this edge.
- **Eligible edge.** Every incident face has the prescribed affine trace. Reversing an oriented side also changes the parameter from $t$ to $1-t$. Both the planar point and the probability vector are unchanged by this combined reversal. This proof also covers the two banks of a cut within one component.

Choose any incident face at each point of $H$ and read its value. Agreement proves independence of the choice. The theorem `Glues.disk` then recovers the original map at every point of each intrinsic disk by composition with its development.

### 3. Pass from one triangle to the entire segment

Let $\gamma(t)=(1-t)x+ty$ for $x,y\in H$. The inverse images of the closed triangles form a finite closed cover of $[0,1]$. Define

$$
P(t)\quad\Longleftrightarrow\quad
\|\phi(x)-\phi(\gamma(t))\|_{\mathrm{cut},b}
     \le \frac{2}{\sqrt{3}}\,t\,\lVert x-y\rVert_2 .
$$

The assertion holds at $0$. If $s\le t$ lie in one cover member, the triangle inequality for the cut norm and the face estimate propagate $P(s)$ to $P(t)$, since $\lVert\gamma(t)-\gamma(s)\rVert_2=(t-s)\lVert x-y\rVert_2$.

The lemma `propagate` takes the supremum $u$ of the parameters satisfying $P$. The finite union of the closed members meeting that set is closed, so one such member contains $u$ and some successful parameter $s\le u$. This proves $P(u)$. If $u<1$, the same argument applied to $(u,1]$ finds a member containing $u$ and some $t>u$. Propagation then contradicts the supremum. Consequently $P(1)$ holds.

This proof needs no prior continuity of the glued map. It covers segments passing through vertices, lying along edges, or having identical endpoints.

### 4. Recover the original continuity and cut specifications

The difference of two probability vectors has zero sum. The earlier cut-norm lower bound gives, for the least off-diagonal distance $\sigma>0$,

$$
\frac{\sigma}{2}|\phi_i(y)-\phi_i(x)|
\le \|\phi(x)-\phi(y)\|_{\mathrm{cut},b}.
$$

A single radius $\delta=(\sigma/2)\varepsilon/(2/\sqrt3)$ works for all hull points and all coordinates. This proves continuity on $H$. Each signed pairing is bounded by the cut norm, so the same $\phi$ satisfies

$$3(F_D(x)-F_D(y))^2\le 4\,\mathrm{distSq}(x,y)$$

for every cut $D$ and all $x,y\in H$.

## Geometric checks

- `square_glued` finds two distinct triangles of a unit square in one retained component. On the entire ineligible diagonal both face maps coincide with the glued map.
- `spoke_glued` uses $(0,0),(1,0),(0,1),(-1,-1)$. It proves that the two faces meeting along the spoke $02$ belong to distinct components. For every valid family and every $t\in[0,1]$, the face maps evaluated in opposite directions and the glued map give the same affine probability vector.

## Verification and source guide

| Files | Contents |
|---|---|
| `HullRead.lean`, `HullTraces.lean` | Face lifts, distance preservation, sites and both edge rules |
| `HullFamily.lean`, `HullAgreement.lean` | Component choices, intersection cases, pasting, uniqueness |
| `HullSegments.lean` | Finite closed cover propagation and the straight-segment estimate |
| `HullBounds.lean`, `HullContinuity.lean` | Hull specification, simultaneous bounds, uniform continuity |
| `HullGluing.lean`, `HullTransfer.lean` | Main results and conditional passage to the plane |
| `HullChecks.lean`, `HullAudit.lean` | Examples, printed statements and axiom audit |

Version 0.25.0 adds 10 source modules with 69 audited declarations, including 58 theorems. The cumulative archive contains 296 source modules and 25 reports covering 2,289 distinct audited declarations. The audit dependencies are subsets of `propext`, `Classical.choice` and `Quot.sound`.

The isolated build compared the E4 baseline sources and audit modules with the archived release. It reused compiled dependencies and rebuilt nine relevant earlier modules and all ten new source modules. The two runs of `HullAudit.lean` produced identical output. The supplementary kernel replay checks project constants against the imported Lean and Mathlib environment and excludes unsafe or partial entries. The reports are in `hull-audit-output.txt` and `verification/kernel-replay.txt`.

To reproduce the checks from source, run these commands from the extracted `UltrametricPotentials` folder with the pinned Lean and Mathlib versions.

```sh
lake update
lake build
lake env lean -DwarningAsError=true HullAudit.lean
lake env bash verification/replay.sh
```

**Remaining work.** Theorem 1.1 still requires a nonexpanding retraction onto the convex hull in the explicit Euclidean distance, and a hull map for collinear sites. The retraction theorem in this archive is conditional. The noncollinear hull proof has no projection hypothesis.
