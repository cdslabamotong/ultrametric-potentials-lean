# The cluster-partition identity

The main proof is `UltrametricPotentials.cluster_partition_identity` in
`ClusterNorm.lean`. The declaration `equation_2_1` in `Equation21.lean` expands
the indexing sets and states the same result with two attained maxima.
The proofs work for any positive ultrametric on n ≥ 2 labels. They are
independent of the proposed geometric extension in Theorem 1.1.

## Exact statement

Write z(C) for the sum of the weights in C. For a nonempty proper cut D,
the coefficient f_D(i) is half the minimum distance to the opposite side,
with a positive sign inside D and a negative sign outside D. These are
the same `Cut` and `signed` definitions as in `Theorem11.lean`.

For a vector z whose total is zero, Proposition 2.1 asserts

$$
\max_D\left|\sum_i f_D(i) z_i\right|
=\frac{1}{2}\max_{\mathcal P} \sum_{C\in\mathcal P} h(C^+) |z(C)|.
$$

The right maximum runs over every exact cover by proper clusters, with
each label in exactly one block. Blocks may come from different levels
of the hierarchy. The expression uses the height of each block's parent.

The following example can be checked in a new Lean file after the build.

```lean
import Equation21

open UltrametricPotentials

example {n : ℕ} (hn : 2 ≤ n) (b : Table n)
    (u : PositiveUltra b) (z : Fin n → ℝ) (hz : ∑ i, z i = 0) :
    cutNorm b z = (1 / 2 : ℝ) * maxScore b z :=
  cluster_partition_identity hn u hz
```

## Proof map

1. **Recover the hierarchy.** In `Clusters.lean`, a cluster is an equivalence
   class at a nonnegative threshold. Recentering a ball shows that intersecting
   clusters are nested. The parent is the intersection of all strict
   superclusters. For any i in a proper cluster C, choose an outside label j
   nearest to i. The closed ball about i of radius b(i,j) contains C and j.
   Every strict supercluster contains this ball. Its diameter is attained by
   i and j. This proves `Cluster.parent_ball`, including ties at a merge.
2. **Upper bound.** In `Partitions.lean`, maximal clusters on which a
   nonconstant function g is constant cover each label exactly once. Each
   parent contains a different value. If unequal values obey
   2 max(|g(i)|, |g(j)|) ≤ b(i,j), the magnitude on C is at most h(C⁺)/2.
   Regroup the pairing by blocks and apply the triangle inequality.
   Constants pair to zero. In `CutBlocks.lean`, `signed_compatible` checks
   this hypothesis for every cut. This gives `cut_to_partition`.
3. **Lower bound.** Start with any proper cluster partition. If all block
   masses vanish its score is zero. Otherwise the zero total forces both
   positive and negative masses. Take D to be the union of blocks of
   nonnegative mass. Each block is monochromatic. All its members have
   identical distances to every outside label, so the signed coefficient
   on the block is constant. Its magnitude is at least h(C⁺)/2 because
   every label across the cut lies outside C. Its sign agrees with the
   block mass whenever that mass is nonzero. Summing the contributions
   proves `ProperPartition.cut_bound` for this partition, even when
   adjacent blocks of the same sign coalesce. This gives `partition_to_cut`.
4. **Maxima.** `cutNorm_max` and `maxScore_max` prove that the suprema in
   the definitions are attained, using finiteness and nonempty indexing
   sets. Both results hold without a zero-total assumption. Combining
   the two bounds yields the equality and Corollary 2.2.
5. **Check the hypothesis.** `two_label_check` proves that for any positive
   ultrametric on two labels and z = (1,1), the cut maximum is zero and
   half the partition maximum is strictly positive.

## Further verified statements

| Draft 2 result | Lean declaration |
| --- | --- |
| Proposition 2.1 for the Section 1 bottleneck table | `IsBottleneck.cluster_identity` |
| Corollary 2.2 | `compatible_bound` |
| Lower bound by half the minimum separation times the ℓ¹ norm | `cutNorm_lower` |
| Norm laws, including definiteness on the zero-sum space | `cutNorm_nonneg`, `cutNorm_eq_zero`, `cutNorm_triangle`, `cutNorm_homogeneous` |
| Equidistant case | `cutNorm_equidistant` |
| Equivalence of simultaneous cut bounds and a norm bound | `simultaneous_iff_norm` |
| Equivalent partition test for the squared bound in Theorem 1.1 | `simultaneous_iff_partitions` |

The norm laws are proved individually. The project does not install a
Mathlib normed-space instance. The final equivalence applies to any proposed
map whose coordinates sum to one. Constructing such a map with all the other
required properties remains the open proof obligation in this project.
