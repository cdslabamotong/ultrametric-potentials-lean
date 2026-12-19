# From triangle trees to intrinsic polygonal disks

**Draft 8, Section 6.4 · Task E4 · Lean 4.19.0 · Version 0.24.0**

A component with $m$ triangles gives a positive abstract polygonal disk with **$m+2$ corner occurrences**. Each triangle occurs exactly once. Two triangles share a numbered side precisely when the retained dual graph joins them. Site labels may repeat.

The main result is `UltrametricPotentials.Assembly.task_E4` in `TreeAssembly.lean`. The further theorem `component_coordinates` supplies a single probability map on that disk, with all its eligible side traces and intrinsic Lipschitz constant $2/\sqrt{3}$.

## Statement and inputs

Fix a finite family $p$ of distinct planar sites and its bottleneck table $b$. Let $F$ be a straight-line triangulation as in E2 that retains every eligible segment. Let $D$ be any connected component of the graph on $F$ that joins triangles across ineligible interior edges. Write $U$ for the set of faces of $D$.

For every $D$, there are a last index $N$, a numbered polygon `T : Pattern N`, and a label function $\iota$ for which `Sheet p b U T ι` holds. Only the indices $0,\ldots,N$ are used. The sheet provides

- $N=|U|+1$, giving $N+1=|U|+2$ corners.
- Strictly positive oriented areas at the placement $s\mapsto p_{\iota(s)}$.
- A recursive decomposition by numbered triangles, recording exactly which sides are cut. The closing side $N\to0$ is included.
- A bijection of faces given by sending each face to its three site labels.

`of_forest` uses the acyclicity hypothesis directly. `task_E4` obtains it from E3. `plane_disks` starts with just injectivity and a noncollinear triple, then supplies one common bottleneck table, triangulation, and forest for all the disks.

## Using the theorems

```lean
import TreeAssembly
open UltrametricPotentials UltrametricPotentials.Delaunay
open UltrametricPotentials.Dual UltrametricPotentials.Assembly
open UltrametricPotentials.Moments.Present
open scoped Classical

variable {n : ℕ} {p : Sites n} {b : Table n}
variable {F : Finset (Set (Fin n))}

example (hp : Function.Injective p) (hb : IsBottleneck p b)
    (u : Triangulates p F) (keep : Retains F p b)
    (D : (retained p b F).ConnectedComponent) :
    ∃ (N : ℕ) (T : Pattern N) (ι : ℕ → Fin n),
      Sheet p b D.supp.toFinset T ι :=
  task_E4 hp hb u keep D

example (hp : Function.Injective p) (hb : IsBottleneck p b)
    (u : Triangulates p F) (keep : Retains F p b)
    (D : (retained p b F).ConnectedComponent) :
    ∃ (N : ℕ) (T : Pattern N) (ι : ℕ → Fin n),
      N + 1 = D.supp.toFinset.card + 2 ∧
      Sheet p b D.supp.toFinset T ι ∧ ∃ φ, LocalWeights p b T ι φ := by
  obtain ⟨N,T,ι,h,w⟩ := component_coordinates hp hb u keep D
  exact ⟨N,T,ι,by rw [h.size],h,w⟩
```

## Construction

**1. Root the tree at a free side.** A finite tree has a vertex with at most one neighbor. The corresponding triangle has a side across which no adjacency is retained. Choose such a side as the closing side. This argument includes the isolated triangle.

**2. Remove the root triangle.** Orient its vertices as $(i,k,j)$, with the incoming side traversed as $j\to i$. Each of the other two sides has at most one retained neighbor. Distinct neighbors lie in disjoint branches after deletion of the root, since a connection between them would give a cycle. Every remaining face belongs to one of those branches. Thus, for branch sizes $m_L,m_R$,

$$m=1+m_L+m_R.$$

**3. Number the corners.** Recurse on each smaller branch. An empty branch contributes a single boundary side. At a fork occupying $[l,r]$, the middle index $q$ satisfies $l<q<r$. The children occupy $[l,q]$ and $[q,r]$, and the new face is $\{l,q,r\}$. The construction uses the same `Pattern` and `Splits` as the disk theorem. The two child intervals meet only at $q$. The index $q$ is fresh even if the site $k$ already labels another corner. Counting the numbered faces and comparing their label images with $U$ rules out duplicates.

**4. Verify the gluing.** A `Port` is an oriented side of a numbered triangle in its counterclockwise traversal. At a nonempty child, the parent and child traverse their common side in reverse directions. An empty child leaves a successive pair of indices. At the top level the closing side completes the rim. Planar incidence uniqueness identifies the opposite face whenever there is a seam.

| Theorem in `Assembly` | Verified property |
|---|---|
| `Sheet.face` and `Sheet.occurrence` | A unique matching face exists in each direction. |
| `Sheet.glue` and `Sheet.pair` | Each retained adjacency gives a reversed pair of ports with the correct labels, and each such pair gives a retained adjacency. |
| `Sheet.adj_iff` | Adjacency of the original faces is equivalent to a common numbered side in opposite directions. |
| `Sheet.rim_iff` and `Sheet.rim_once` | A directed face side lies on the rim exactly when it is eligible or has no opposite triangle. Every directed rim side belongs to exactly one face. |
| `Sheet.mark_iff` | Two face corners are equal in the intrinsic quotient exactly when the equivalence relation generated by paired side endpoints identifies them. |
| `Sheet.develop` | The planar image of a numbered simplex is the closed triangle of its original face. |

The corner assertion needs more than the count of vertices. For a fixed index $s$, follow the triangles containing $s$. If the parent triangle also contains $s$, every incident child reaches the parent through its base at $s$. Otherwise all triangles containing $s$ belong to the same child. Induction therefore connects them through seams containing $s$. Conversely, each of those steps preserves the index. Strict positivity ensures the metric quotient keeps distinct indices separate.

## Applying the intrinsic disk theorem

For any corner indices $s,t$, every finite face walk between the two corners has length at least the length of its developed chord. Taking the infimum gives

$$
b_{\iota(s),\iota(t)}
\ \le\ \lVert p_{\iota(s)}-p_{\iota(t)}\rVert_2
\ \le\ d_X(s,t).
$$

`corner_lower` proves the resulting bound under the original bottleneck specification. If the directed side is eligible, `Sheet.eligible_rim` lifts it to the rim and proves $d_X(s,t)=b_{\iota(s),\iota(t)}$. This is the tightness hypothesis of the previously verified disk theorem.

`Sheet.coordinates` applies `Moments.Flip.disk_coordinates`. The resulting `LocalWeights` specifies a single continuous probability vector $\phi$ on the disk, with $\phi(s)=e_{\iota(s)}$ at every corner. For an eligible side in its directed parameter $0\leq r\leq1$, the trace is

$$\phi((1-r)s+rt)=(1-r)e_{\iota(s)}+r e_{\iota(t)}.$$

Here the argument of $\phi$ denotes the abstract edge point. The bound for the same map is

$$\|\phi(x)-\phi(y)\|_{\mathrm{cut},b}\leq \frac{2}{\sqrt3}\,d_X(x,y).$$

## Checks and limits

- `singleton_disk` proves that a one-face sheet has three corner indices and exactly one numbered face.
- `square_seam` applies E2–E4 to the unit square. The two distinct face occurrences traverse the interior diagonal in opposite directions. The diagonal is ineligible and is absent from the rim.
- `repeated_corner` uses the fan with center $(0,0)$ and outer sequence $(1,0),(0,1),(-1,-1),(1,0)$. Its two copies of $(1,0)$ have positive intrinsic distance. This is a separate test of a slit disk. The fan was chosen to test repeated labels independently of the eligible graph.

**Remaining proof in Section 6.4.** The theorem supplies maps on individual intrinsic disks. The next step is to pull them back to the closed planar triangles and prove that the resulting values agree on all intersections, including opposite parametrizations of a cut edge. The hull Lipschitz estimate, the collinear case and the projection to the hull still need formal verification for Theorem 1.1.

## Files and verification

| Source | Purpose |
|---|---|
| `TreeBranches.lean` | Rooted pieces, separation in a forest, leaf existence |
| `TreeSides.lean`, `TreeSlots.lean` | Side incidence, free bases and disjoint branches |
| `TreeArms.lean`, `TreeNumbering.lean` | Recursive construction, positivity, counting and numbering |
| `TreeSeams.lean`, `TreeCorrespondence.lean` | Classification of directed sides and exact face correspondence |
| `TreeGeometry.lean`, `TreeCorners.lean` | Development, intrinsic distances, corner identifications and rim incidence |
| `TreeAssembly.lean` | Main E4 theorems and application of the disk theorem |
| `TreeChecks.lean`, `TreeAudit.lean` | Examples, statements and axiom audit |

The release adds 11 source modules with 101 explicitly audited declarations, including 78 theorems. The cumulative archive contains 286 source modules and 24 audit reports covering 2,220 distinct declarations. The audits use only subsets of `propext`, `Classical.choice` and `Quot.sound`.

Run these commands in the extracted `UltrametricPotentials` directory with the pinned Lean and Mathlib versions.

```sh
lake update
lake build
lake env lean -DwarningAsError=true TreeAudit.lean
lake env bash verification/replay.sh
```

The verification run compared every E3 source and audit module with the archived release and the previously checked baseline. It reused compiled dependencies and rebuilt eight relevant earlier modules and all eleven E4 modules in a separate directory. The two executions of `TreeAudit.lean` produced identical reports. See `tree-audit-output.txt` for the results. The supplementary replay checks project constants against the imported Lean and Mathlib environment, excluding unsafe or partial entries. Its log is `verification/kernel-replay.txt`.
