# Section 7 · Group potentials and the Steiner ratio

**Draft 9, pp. 29–30 · Lean 4.19.0 · Mathlib v4.19.0 · Release 0.28.0**

For any family $P$ of at least two distinct points of the Euclidean plane, Lean proves

$$
 S(P) \geq \frac{\sqrt{3}}{2} M(P).
$$

Here $M(P)$ is the minimum spanning tree length on the given points. $S(P)$ is the infimum of lengths of finite networks connecting them, with extra vertices allowed anywhere in the plane. The unit equilateral triangle has $M=2$ and $S=\sqrt{3}$. The theorem `steiner_ratio` proves that $\sqrt{3}/2$ is the **attained minimum** of $S(P)/M(P)$ over all these finite configurations.

The previous release embedded in Draft 9 ended at Theorem 1.1. This release proves the network consequences using that theorem. The PDF itself is unchanged.

## Where to start

Read the last theorem, `explicit_bound`, in `SectionSeven.lean`. Its statement uses only standard Lean and Mathlib notions. There is no project-specific definition to unfold in that statement. The only inputs are a natural number $n\ge 2$, a function from the $n$ labels to pairs of reals, and its injectivity. In particular, the user of this theorem supplies no extension map, optimal tree, bottleneck data or comparison inequality.

The theorem exhibits a positive number $L$ and proves two facts about it.

1. $L$ is the least sum of Euclidean edge lengths among graphs on the original labels in which every pair can be joined by an undirected path.
2. Every connected finite union of closed segments covering the sites has total segment length at least $(\sqrt{3}/2)L$. The bound holds for the infimum of these lengths.

Distances are written explicitly as $\sqrt{(x_1-y_1)^2+(x_2-y_2)^2}$. The product topology is used for connectedness. The distance formula avoids using the default sup metric on pairs. A union covering at least two sites is nonempty, so Mathlib's `IsPreconnected` gives connectedness here.

For the shorter formulation, the following file is included as `Check7.lean`.

```lean
import SectionSeven

open UltrametricPotentials UltrametricPotentials.Network

example {n : ℕ} (hn : 2 ≤ n) (p : Sites n) (hp : Function.Injective p) :
    Real.sqrt 3 / 2 * M p ≤ S p := gilbert_pollak hn p hp

#check UltrametricPotentials.Network.explicit_bound
#check UltrametricPotentials.Network.steiner_ratio
#print axioms UltrametricPotentials.Network.explicit_bound
#print axioms UltrametricPotentials.Network.steiner_ratio
```

## Correspondence with the manuscript

All names below are in `UltrametricPotentials.Network`. The entry point `SectionSeven.lean` imports all the network modules.

| Draft 9 | Formal result | What is checked |
|---|---|---|
| §7.1, placed labels | `restriction`, `restricted_law`, `placed`, `one_placed` | The placed bottleneck dominates the restricted ultrametric. Tight pairs are eligible. One field handles every group and every point of each tight segment. A single placed label gives a constant field. |
| (7.1) | `partition_time`, `signed_sum`, `offset`, `mix_trace`, `Law.absolute` | The group charge differs from the signed potential by a label-independent constant for nonempty proper groups. The empty and full groups give zero and $-H$. The absolute bound has constant $K=2/\sqrt{3}$. |
| (7.2) | `charge_branch`, `Law.branch` | The potential of a finite union dominates the sum. The proof even permits overlapping groups. |
| (7.3) | `telescope`, `network_with_slack`, `contact`, `wire_contact` | The parent sum keeps every internal term and proves its nonnegativity under the child-union rule. The contact bound applies to arbitrary finite connected networks and permits coincident contacts. |
| §7.3, MST identity | `prim`, `plane_mst`, `mst_threshold` | The height sum equals the ordinary MST length. For every minimum tree and threshold $t\ge0$, the number of edges longer than $t$ plus one equals the number of threshold components. Ties are allowed. |
| (7.4) | `network_bound`, `gilbert_pollak`, `geometric_gp`, `explicit_bound` | The planar inequality holds for all finite injective placements with $n\ge2$. |
| Sharpness | `side_one`, `spokes`, `sharp`, `mst_positive`, `steiner_ratio` | Each spoke has length $\sqrt3/3$. The triangle attains equality. Every configuration in the ratio theorem has a positive denominator. |
| (7.5) | `tau_defect`, `junction`, `trivalent`, `correction_flat` | For a rooted trivalent tree specified by `ForkData`, each class meeting all three incident groups contributes half the mass outside the class times its interval width. The total correction is nonnegative and vanishes for a single positive distance scale. |
| (7.6) | `closest`, `single_charge`, `marked_edge`, `marked_segment` | The smaller of the two losses gives the bound for any mark on a closed eligible segment, including the endpoints. |
| Positive disk marks | `representatives`, `price_count`, `marked_charges`, `disk_marks` | One bottleneck table is computed on all corners of the positive intrinsic disk. Every nonempty marked subset receives the lower bound using the restriction of that table. |

### Proof of the planar bound

The key step in `NetPlane.lean` is `network_bound`. It invokes the previously proved `UltrametricPotentials.theorem11` to obtain the table and **one** coordinate map. At the contact $p_i$ assign the group $\{i\}$. Its charge is zero there. The contact inequality therefore reduces to $H\le (2/\sqrt3)L$ for every spanning network of length $L$. The identity $H=M(P)$ and passage to the infimum give (7.4). The proof does not require existence of a Steiner minimizer.

For the marked-edge estimate, the affine trace gives the loss $r(d+\delta)/(2d)$. The second assignment places the missing singleton at the same point as a nearest neighbor, yielding loss $\delta$. The contact theorem permits this coincidence, so both bounds apply to the same network.

### How the models match

- **Heights.** `NetLevels.lean` uses exact finite sums for the step integrals. For each distinct positive distance $r$, the width is $r-r_{\rm prev}$, starting at zero. On $[r_{\rm prev},r)$ the class of $i$ is exactly $\{j:b_{ij}<r\}$. Above the last breakpoint there is one class. `cell_interval`, `partition_time` and `layer` establish the threshold and telescoping identities. This formalization uses finite sums throughout, without a measure-theoretic integration API.
- **Spanning graphs.** `NetTrees.lean` encodes edges by pairs with either orientation. `paths_iff` in `NetPaths.lean` identifies the terminal cut test with pairwise undirected reachability. `Spans.prune` extracts a tree of no greater cost. `realize_tree` constructs a spanning edge set with exactly one fewer edge than vertices. `spanning_minimum` and `steiner_trees` connect the definitions of $M$ and $S$ to graphs on the labels and trees on finite supersets, respectively.
- **Geometric networks.** `NetSubdivision.lean` subdivides segments at terminals and at a chosen witness for every intersecting pair. This covers interior crossings, overlaps and terminals lying inside edges. `distribute` proves that the resulting graph spans the terminals at no greater cost. The reverse construction and `geometric_eq` in `NetGeometry.lean` give equality of the infima. Costs sum the lengths of the listed edges. No separate identification with Hausdorff measure on arbitrary continua is asserted.
- **Tree data.** Equation (7.3) uses a finite parent function with the root excluded from its child lists. Equation (7.5) uses the child groups and the third incident group given by the complement. These equations hold directly for the stated incidence and group conditions. The universal inequality (7.4) imposes no trivalence, choice of root or tree structure on a competitor.

## Reproducing the checks

From the extracted `UltrametricPotentials` directory with Elan, Git and Python 3 installed, run

```sh
lake update
lake build
lake env bash verification/check_section7.sh
```

The script checks the example, regenerates the Section 7 report and reruns Lean's kernel replay. It compares both reports with the included copies. To inspect just the principal statements and axiom dependencies after building, run `lake env lean -DwarningAsError=true Check7.lean`.

### Recorded results

- The 308 earlier library modules were compared byte for byte with release 0.27.0. The isolated build reused compiled dependencies and recompiled `Theorem11`, `Checks`, `Comparison`, `Theorem11Proof` and all 19 new modules with warnings treated as errors. The two runs of `NetworkAudit.lean` produced identical output.
- `network-audit-output.txt` covers 161 named declarations, including 113 theorems. All 28 reports together cover 2,546 distinct declarations. The only axioms reported for `gilbert_pollak`, `steiner_ratio` and `explicit_bound` are `propext`, `Classical.choice` and `Quot.sound`.
- `verification/kernel-replay.txt` records successful replay of 5,630 distinct constants across 327 library modules over the imported Lean and Mathlib environment. The replay merged 10 duplicate entries and excluded 952 unsafe or partial entries. It rejects new project axioms and direct references to `sorryAx`.

### Scope of the result

This is a kernel-checked formalization of the finite network claims in Draft 9. The replay uses Lean's own kernel. An independent review should begin with the literal statement of `explicit_bound` and the model equivalences above. The result establishes sharpness by example. The manuscript's open questions about strictness for every full tree with more than three leaves and the classification of all equality cases remain open in this formalization.
