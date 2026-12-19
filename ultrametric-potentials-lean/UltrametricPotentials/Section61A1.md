# Draft 7, Section 6.1 · The compact probability simplex

**Task A1 is verified in Lean 4.19.0.** The theorem `task_A1` applies to
every finite positive ultrametric on $q\ge 2$ labels. The target is the
same `MassVector D` used to glue the maps in [Section 5.2](Section52C3.md).
All declaration names below are relative to
`UltrametricPotentials.Moments.Flip`.

## Statement

Let $\Delta_q$ consist of nonnegative vectors $w$ of total mass one.
For each nonempty proper cut $C$ let $f_C$ be the signed potential on labels.
Writing $F_C(w)=\sum_k f_C(k)w_k$, equip the simplex with
$$
d_b(u,v)=N_b(u-v)=\max_C |F_C(u)-F_C(v)|.
$$

The identity on weights is a homeomorphism from the ordinary coordinate
simplex to $(\Delta_q,d_b)$. In particular, the latter space is compact.
The metric instance in [SimplexMetric.lean](SimplexMetric.lean) uses the
zero-mass norm theorem to separate distinct probability vectors.

## Proof

1. In the usual product topology the nonnegativity inequalities and
   total-mass equation are closed. Each entry is bounded by the sum, hence
   by one. Thus the coordinate simplex is a closed subset of the compact
   cube $[0,1]^q$. This is `MassVector.coordinates_compact`.
2. If the weights converge coordinatewise, each $F_C$ converges by the
   finite sum formula. Given $\varepsilon>0$, all cut differences are
   eventually below $\varepsilon$ at once, because the cut set is finite.
   This applies even if the maximizing cut changes. Conversely each $F_C$
   is 1-Lipschitz for $d_b$. See
   [SimplexConvergence.lean](SimplexConvergence.lean).
3. The identity on weights is consequently a continuous bijection from
   the compact coordinate simplex to the metric simplex. The target is
   Hausdorff, so the inverse is continuous. This gives
   `MassVector.coordinateHomeomorph` and the `CompactSpace` instance in
   [SimplexCompact.lean](SimplexCompact.lean).

These results give the equivalence of convergence in $d_b$, coordinatewise
convergence and convergence against every signed cut. The statements use
arbitrary filters so that they apply in product spaces.

## Application to a fixed triangulation

Let $T$ be the abstract pattern and $S_T$ the union of its closed abstract
faces. The type `Collapse.Point T.faces` is defined before taking a
metric quotient. It stays fixed through degenerations.

[SimplexProducts.lean](SimplexProducts.lean) proves that
$\mathcal A_T\times\Delta_q^{S_T}$ is compact for the product topology.
Here $\mathcal A_T$ is the compact set of normalized admissible placements
from `Present.fixed_compact`. The function coordinate includes **all**
maps. The result uses Tychonoff compactness with no countability assumption
on $S_T$. Only the single simplex is used in the subsequence theorem.

| Declaration | Use |
|---|---|
| `task_A1` | Compactness of the entire simplex under the cut metric |
| `MassVector.tendsto_iff_cuts` | Convergence tested by the finitely many signed cuts |
| `MassVector.tendsto_iff_coordinates` | Equivalence with convergence of the weights |
| `MassVector.subsequence` | One subsequence converges in the cut metric and in every coordinate |
| `MassVector.maps_compact` | Compactness of the space of all maps with pointwise convergence |
| `MassVector.maps_tendsto_iff` | Pointwise convergence tested at each point and label |
| `MassVector.continuous_eval_weight` | Continuity of the weight at a fixed point and label |
| `MassVector.continuous_eval_distance` | Continuity of the cut distance at two fixed points |
| `fixed_ambient_compact` | Compactness of the product with the fixed placement set |

**Scope.** The constrained set of maps still needs a closedness proof.
The sides $J$ on which affine interpolation is prescribed must stay fixed
from the input disk. The descent to zero-distance classes and compactness
of the good squared-distance vectors are further steps.

## Reproduction

Use the build instructions in [README.md](README.md). After `lake build`,
run `lake env lean SimplexAudit.lean`. Its report is
`simplex-audit-output.txt`. The audit covers all 19 theorems, three
definitions and one instance in the new modules. The following examples
exercise the result at the smallest allowed label count and on an
arbitrary abstract disk.

```lean
import SimplexProducts
import BinaryInterval

open UltrametricPotentials UltrametricPotentials.Moments
open Flip Collapse Present Filter Topology

example : CompactSpace (MassVector TwoLabel.unitLabels) := inferInstance

example {q : ℕ} (D : LabelMetric q) :
    IsCompact (Set.univ : Set (MassVector D)) := task_A1 D

example {n q : ℕ} (D : LabelMetric q) (T : Pattern n) (b cap : Moments.Table) :
    IsCompact (Present.slice T b cap ×ˢ
      (Set.univ : Set (Point T.faces → MassVector D))) := fixed_ambient_compact D T b cap

example {q : ℕ} {D : LabelMetric q} {ι S : Type*} {l : Filter ι}
    {u : ι → S → MassVector D} {f : S → MassVector D}
    (h : ∀ x k, Tendsto (fun i => (u i x).weights k) l (𝓝 ((f x).weights k))) (x y : S) :
    Tendsto (fun i => cutNorm D.table ((u i x).weights - (u i y).weights)) l
      (𝓝 (cutNorm D.table ((f x).weights - (f y).weights))) :=
  ((MassVector.continuous_eval_distance D x y).tendsto f).comp
    (MassVector.maps_tendsto_iff.mpr h)
```
