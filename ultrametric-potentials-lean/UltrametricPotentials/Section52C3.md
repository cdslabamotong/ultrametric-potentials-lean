# Draft 6, Section 5.2 · Gluing across a tight diagonal

**Task C3 is verified with Lean 4.19.0 and Mathlib 4.19.0.** On the disk
obtained by inserting the diagonal, the two specified solutions determine
one map. Its restrictions agree with both solutions everywhere. It has
the same Lipschitz constant and satisfies all original boundary conditions.
A separate theorem transports the entire boundary function back to the
disk before insertion.

## Statement in probability coordinates

Let $Z$ be the positive intrinsic disk after insertion. Let $i,j$ denote
the two ends of the internal edge, and let $\ell(k)$ be the label at
corner occurrence $k$. The set of $q\ge 2$ labels carries a positive
ultrametric $b$. Distinct occurrences may have the same label. Assume

$$
b_{\ell(k)\ell(l)}\le d_Z(k,l)\quad\text{for all } k,l,\qquad
b_{\ell(i)\ell(j)}=d_Z(i,j).
$$

Cut along $ij$ by [Task C1](Section52C1.md). Supply one solution on
each piece, using the **same** label set, ultrametric and coordinates.
On each piece the weights are nonnegative, sum to one, take the vertex
values at all marked corners, interpolate linearly on every tight
boundary side, and satisfy the simultaneous estimate for every signed cut.

[glue_coordinates](CoordinateGluing.lean) proves there is a unique
$\varphi$ with these properties on $Z$ **and the given restrictions**.
For the material point $z(t)$ of the diagonal oriented from $i$ to $j$,

$$
\varphi(z(t))=(1-t)e_{\ell(i)}+t e_{\ell(j)}
\qquad(0\le t\le1).
$$

All signed potentials $F_D(x)=\sum_k s_D(k)\varphi_k(x)$ obey

$$
|F_D(x)-F_D(y)|\le \frac{2}{\sqrt{3}}\,d_Z(x,y).
$$

The proof of [CoordinateMap.continuous](DiskCoordinates.lean) gives
continuity for every coordinate using the positive separation of the
label metric. The statement quantifies over a single map for all cuts.

## Proof

1. **Identify the entire common edge.** By [Task C2](Section52C2.md),
   the closing side in each piece is tight. The two copies run in
   opposite directions. At the same point their prescribed values are
   $J(a,b,t)$ and $J(b,a,1-t)$. Reversibility gives equality even at
   the endpoints. The exact intersection theorem from C1 then covers
   every pair of representatives of a common point. See
   [Division.compatible](SeamTraces.lean).
2. **Define the parent map.** Each point belongs to at least one
   embedded piece. Injectivity within each piece and agreement on their
   intersection give a single value satisfying both restriction
   equations. The covering also gives uniqueness for fixed child maps.
   See [Division.paste_exists and paste_unique](PastedMap.lean).
3. **Estimate distances.** For two points in one piece use the
   inclusion isometry. For points $x,y$ on different pieces, C2 supplies
   a seam point with $d_Z(x,y)=d_L(x,z_L)+d_R(z_R,y)$, where $z_L,z_R$
   represent that same point. Since $f(z_L)=g(z_R)$, the triangle
   inequality gives
   $$
   d(f(x),g(y))\le K d_L(x,z_L)+K d_R(z_R,y)=K d_Z(x,y).
   $$
   This argument in [Division.across_bound](PastedMap.lean) uses the
   intrinsic metrics and allows overlaps in the planar development.
4. **Recover the original sides.** Every directed outer side occurs
   in a child chain, including the step from the last index to zero.
   The inclusion sends its parameterized points to the parent points.
   The isometry transfers tightness, so the child trace gives the
   required parent trace. See [Division.realizes_paste](OuterTraces.lean).
5. **Return over insertion.** [Insertion.transfer_rim](RimTransfer.lean)
   prescribes the entire attained outer boundary function as a trace
   rule. The equivalence from [Task B](InsertVisible.lean) transports
   feasibility back over the route. Descending to the original
   quotient preserves that rule, including on slack sides. Equality of
   the corner tables recovers the tightness tests. No identification
   of interior points of the two quotient spaces is assumed.

## Lean entry points

All names below lie in `UltrametricPotentials.Moments.Flip`.

| Entry point | Result |
|---|---|
| [task_C3](GlueDivision.lean) | Unique gluing for fixed maps into a general metric target with reversible interpolation |
| [Division.glue_cases](GlueDivision.lean) | Induction step for a divided disk, given the smaller cases |
| [Insertion.pullback](InsertionGluing.lean) | Same outer boundary values before insertion |
| [selected_glue](InsertionGluing.lean) | Solution on the selected positive minimizer given the smaller cases |
| [MassVector.affine](SimplexMetric.lean) | Affine interpolation in the probability simplex with the cut-norm distance |
| [CoordinateMap](DiskCoordinates.lean) | Common probability data, all cuts and all tight sides |
| [Insertion.glue_coordinates](CoordinateGluing.lean) | Coordinate solutions on both presentations, agreeing on the boundary |
| [TwoLabel.quadrilateral](PastingChecks.lean) | Explicit nonconstant example without any assumed child solution |

## Application to the selected positive minimizer

[selected_coordinates](SelectedCoordinates.lean) starts with a positive
selected minimum on at least four corners, positive objective weights
and the induction hypothesis for smaller positive disks over the same
label metric. It obtains the inserted diagonal and both admissible
children from C1 and C2, applies the hypothesis twice, then glues and
transfers the solution back. Its conclusion is a coordinate map on the
selected disk itself. The proof derives the ultrametric and diagonal
conditions of the occurrence table from the original label metric.
This result does not assume the existence of maps on the parent.

## Exact example

The vertices in order are $(0,0),(1,-1),(1,0),(0,1)$, with labels
$0,1,1,1$ and label distance one. The edge $02$ is tight. For each child
the [finite extension formula](BinaryInterval.lean) takes the minimum of
one and the values $\ell(k)+d(x,k)$ over its corners. This scalar map is
1-Lipschitz. Equality in the endpoint bound forces the
[affine trace](BinaryEdges.lean) on each tight side. Its
[probability vector](BinaryMaps.lean) is $(1-r,r)$.
The theorem glues the two maps and checks the following values exactly.

| Directed edge | Parameter | Weights |
|---|---|---|
| $0\to2$ | $1/3$ | $(2/3,1/3)$ |
| $3\to0$ | $1/3$ | $(1/3,2/3)$ |

## Reproduction

See [README.md](README.md) for setup. This example is compiled in the
clean build.

```lean
import PastingChecks
import SelectedCoordinates
open UltrametricPotentials UltrametricPotentials.Moments
open Intrinsic Present Reduce Realize Flip

example {n i j : ℕ} {M : Model n} {Y : Type*} [MetricSpace Y]
    {v : Fin (n+1) → Y} {u : Fin (n+1) → Fin (n+1) → ℝ}
    {K : ℝ} {J : Interpolation Y} (d : Division M i j)
    (l : ChildInput d.left u) (r : ChildInput d.right u)
    {f : d.left.child.Space → Y} {g : d.right.child.Space → Y}
    (lf : Realizes d.left.child (d.left.values v) (d.left.bounds u) K J f)
    (rg : Realizes d.right.child (d.right.values v) (d.right.bounds u) K J g) :
    ∃ F, d.Pastes f g F ∧ Realizes M v u K J F := by
  obtain ⟨F,⟨a,b,_⟩,_⟩ := task_C3 d l r lf rg
  exact ⟨F,a,b⟩
```

Run `lake env lean PastingAudit.lean` after building. The report
`pasting-audit-output.txt` contains signatures and axiom dependencies for
the 63 new theorems. The only permitted dependencies in this audit are
`propext`, `Classical.choice` and `Quot.sound`.

**Scope.** C3 finishes the step from child solutions to a parent solution.
The smaller cases are an explicit hypothesis in `selected_coordinates`. The
two-label example supplies its own solutions. No general induction or
extension to the whole plane is inferred from this example. Theorems
3.1 and 1.1 remain unproved in this Lean project.

