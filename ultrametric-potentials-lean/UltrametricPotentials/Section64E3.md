# The dual forest lemma

**Draft 8, Section 6.4, page 23 · Task E3 · Lean 4.19.0 · Version 0.23.0**

Take a straight-line triangulation of the convex hull containing every eligible edge. Make a graph whose vertices are its triangles. Join two distinct triangles when they share an ineligible side. **Every edge of this graph is a bridge, so every connected component is a tree.** This includes a component consisting of one triangle.

The main theorem is `UltrametricPotentials.Dual.task_E3` in `DualForest.lean`. The conclusion is Mathlib's `SimpleGraph.IsAcyclic`. The proof uses a potential on the primal vertices and signed crossing counts on dual walks. It needs neither the Jordan curve theorem nor a general position hypothesis.

## Specification

Write $p_i$ for the site of index $i$, $b$ for the bottleneck table and $F$ for the finite family of triangular faces. The four inputs to `task_E3` are

- `Function.Injective p`, so different indices represent distinct points.
- `IsBottleneck p b`, the original threshold specification in `Theorem11.lean`.
- `Delaunay.Triangulates p F`, the geometric triangulation specification from E2.
- `Delaunay.Retains F p b`, which puts every eligible pair among the edges of $F$.

`Dual.Face F` is the type of actual members of $F$. There is no exterior vertex. `Dual.retained_iff` proves the exact adjacency rule for any two faces $A,B$.

$$
A\sim B \iff A\ne B\ \text{ and }\ \exists i\ne j,\quad
A\cap B=\{i,j\}\ \text{ and }\ \neg\operatorname{Eligible}(p,b,i,j).
$$

`Dual.shared_side` proves that the closed geometric triangles meet precisely along $[p_i,p_j]$ with their third vertices on opposite sides. `Dual.interior_adjacency` proves that every ineligible edge with sites on both sides gives such an adjacency.

| Lean declaration | Result |
|---|---|
| `Dual.forest` | A connected spanning relation among the primal edges suffices to block all dual cycles when its crossings are removed. |
| `Dual.task_E3` | The dual retained across ineligible edges is acyclic. |
| `Dual.component_tree` | The graph induced by any connected component is a Mathlib tree. |
| `Dual.unique_path` | Any two reachable triangles have exactly one simple path. |
| `Dual.plane_forest` | From distinct sites and a noncollinear triple, E1–E3 provide the table, connected eligible graph, triangulation, empty-circle property, retention and dual forest together. |

The general theorem `Dual.forest` uses a relation $R$ for which all ordered pairs of sites are connected by finite $R$-paths. An edge is blocked if either orientation is in $R$. The application takes the symmetric relation `Eligible p b`. Task E1 supplies its connectivity. The E2 triangulation supplies the straight-line geometry and the inclusion of this relation. Empty circles are used in E2 to obtain the triangulation, and are unnecessary for the forest argument itself.

## Lean examples

```lean
import DualForest
open UltrametricPotentials UltrametricPotentials.Delaunay
open UltrametricPotentials.Dual

variable {n : ℕ} {p : Sites n} {b : Table n}
variable {F : Finset (Set (Fin n))}

example (hp : Function.Injective p) (hb : IsBottleneck p b)
    (tr : Triangulates p F) (keep : Retains F p b) :
    (retained p b F).IsAcyclic :=
  task_E3 hp hb tr keep

example (hp : Function.Injective p) (hb : IsBottleneck p b)
    (tr : Triangulates p F) (keep : Retains F p b)
    (C : (retained p b F).ConnectedComponent) :
    ((retained p b F).induce C.supp).IsTree :=
  component_tree hp hb tr keep C

example (hp : Function.Injective p) (sp : Spans p) :
    ∃ (b : Table n) (F : Finset (Set (Fin n))),
      IsBottleneck p b ∧ Triangulates p F ∧ Retains F p b ∧
      (retained p b F).IsAcyclic := by
  obtain ⟨b,F,hb,_,tr,_,keep,ac⟩ := plane_forest hp sp
  exact ⟨b,F,hb,tr,keep,ac⟩
```

## Proof

### 1. Values on lower neighbors agree

Choose an affine height $h(x,y)=x+ty$ taking distinct values at the sites. Only finitely many slopes are forbidden. For a fixed site $v$, call a neighbor lower if its height is less than the height of $v$.

Suppose a label on lower neighbors agrees whenever the two neighbors occur in one triangle with $v$. We show that all lower neighbors have the same label. A sufficiently small neighborhood of $v$ meets only triangles incident to $v$, since there are finitely many closed triangles and each triangle containing $v$ has it as a vertex. Choose the neighborhood to be a convex open box.

Take points inside the box on two edges descending from $v$. The joining segment stays inside the box, the convex hull and the strict lower half-plane. Every triangle meeting this segment has a lower vertex, by affinity. If two such triangles meet at a point of the segment, the point belongs to the convex hull of their shared indices, by E2. Hence the two triangles have a common lower vertex.

If the chosen descending edges had different labels, separate the incident triangles into those with the first label and those with a different label on a lower vertex. Their finite closed unions cover the segment and both meet it. Connectedness gives a point common to both unions, contradicting agreement at a common lower vertex. This is `Dual.lower_link`.

### 2. Zero triangular sums give a potential

Let $D(i,j)$ be integer values with $D(i,j)=-D(j,i)$. Suppose their sum around every positively oriented triangle is zero. Process the vertices in increasing height. When adding $v$, a lower neighbor $a$ prescribes the value

$$
g(v)=g(a)-D(v,a).
$$

For lower neighbors $a,c$ in the same incident triangle, the zero sum and the already established equation $D(a,c)=g(c)-g(a)$ make their prescriptions agree. Step 1 propagates this agreement across all lower neighbors. If there are none, set the value to zero. Finite induction gives `Dual.potential`,

$$
D(i,j)=g(j)-g(i)\quad\text{on every triangulation edge}.
$$

If $D$ vanishes on a connected spanning relation of edges, $g$ is constant along that relation and hence on all vertices. Thus $D$ vanishes on every edge. This is `Dual.zero_on_edges`.

### 3. Dual walks have well-defined signed crossing counts

For a dual step from $A$ to $B$ choose the orientation $i\to j$ of the shared side with $A$ on its left. Give that directed edge value $+1$, its reverse $-1$ and all other edges zero. The counterclockwise boundary sum on a triangle $T$ is

$$
\mathbf 1_{T=A}-\mathbf 1_{T=B}.
$$

Uniqueness of the incident triangle on each occupied side, proved in E2, ensures that no other triangle contributes. Adding the assignments for consecutive steps cancels the intermediate terms. The resulting boundary sums depend only on the endpoints of the walk. All protected edges have value zero because no step crosses one.

Subtract the assignments of two walks with the same endpoints. The difference has zero triangular sums and vanishes on the connected protected edges. Step 2 makes it zero on every edge. Thus the walks have the same signed crossing counts, as expressed by `Dual.Current.unique`.

### 4. Each retained adjacency is a bridge

Fix adjacent faces $A,B$. The direct step contributes $+1$ to their oriented shared edge. Any walk from $A$ to $B$ avoiding this adjacency would contribute zero there, since these are the only two faces incident to that edge. Step 3 rules this out. Mathlib's bridge criterion now implies acyclicity. Restricting the graph to any connected component gives a tree.

## Concrete checks

- **Square.** E2 gives exactly one diagonal. The diagonal is ineligible, so the two triangles remain adjacent. `Dual.square_bridge` proves that a retained edge exists and is a bridge.
- **Interior site.** Use the sites $(0,0),(1,0),(0,1),(-1,-1)$. All three spokes from the first site are eligible. `Dual.hub_test` proves on one and the same triangulation that the full dual has a cycle and the retained dual is acyclic. This checks the role of deleting eligible crossings.

## Source map and reproduction

| Files | Contents |
|---|---|
| `DualStar.lean`, `DualLink.lean` | Local convex neighborhoods, lower vertices and propagation of labels |
| `DualPotential.lean` | Finite integration and vanishing along a connected relation |
| `DualSides.lean`, `DualCurrent.lean` | Oriented incidence, boundary sums and uniqueness |
| `DualBridges.lean`, `DualForest.lean` | Mathlib graph, walks, bridges, forest and tree components |
| `DualChecks.lean`, `DualAudit.lean` | Examples, printed statements and axiom audit |

The release adds eight source modules with 78 explicitly audited declarations, including 61 theorems. The cumulative archive contains 275 source modules and 23 audit reports covering 2,119 distinct declarations. The audit uses only subsets of `propext`, `Classical.choice` and `Quot.sound`.

Run the following in the extracted `UltrametricPotentials` directory with the supplied Lean and Mathlib versions.

```sh
lake update
lake build
lake env lean -DwarningAsError=true DualAudit.lean
lake env bash verification/replay.sh
```

The verification run compared the previous sources with the archived E2 release, reused unchanged compiled dependencies, and rebuilt the relevant dependencies and all eight new modules in a separate directory. The axiom audit is in `dual-audit-output.txt`. The supplementary Lean kernel replay checks project constants against the imported Lean and Mathlib environment, excluding unsafe or partial entries. Its log is in `verification/kernel-replay.txt`.

**Remaining scope.** Section 6.4 still needs to turn each tree of triangles into an abstract disk with fresh corner occurrences, then glue the disk maps and finish the plane extension. A site may have several occurrences after cutting. Task E3 proves the tree structure needed for this construction. Theorem 1.1 remains open in the Lean project.
