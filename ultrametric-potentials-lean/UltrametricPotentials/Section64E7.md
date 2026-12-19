# Theorem 1.1 and the collinear case

**Draft 8, Section 6.4 · Task E7 · Lean 4.19.0 · Version 0.27.0**

**The Lean proof of Theorem 1.1 is complete.** The declaration `UltrametricPotentials.theorem11` in `Theorem11Proof.lean` has type `UltrametricPotentials.Theorem11`, the original target. Task E7 supplies the collinear construction. The equivalence proved in E6 then combines it with the noncollinear result.

## What the theorem gives

For every finite family of $n\ge2$ distinct planar sites, there is a bottleneck table $b$ and one continuous map $\phi$ from the plane into the probability simplex. At each site $\phi(p_i)=e_i$. Whenever $i\ne j$ and $\|p_i-p_j\|_2=b_{ij}$, the map satisfies

$$
\phi((1-t)p_i+tp_j)=(1-t)e_i+te_j,\qquad 0\le t\le1.
$$

All eligible pairs are included, including ties. For every nonempty proper cut $D$, write $f_D(i)$ for half the minimum bottleneck distance to the opposite side, with a positive sign inside the cut and a negative sign outside. The same coordinates give

$$
F_D(x)=\sum_i f_D(i)\phi_i(x),\qquad
|F_D(x)-F_D(y)|\le\frac{2}{\sqrt3}\|x-y\|_2.
$$

`theorem11_explicit` expresses the conclusion with ordinary Euclidean lengths, `Continuous φ` and the expanded conditions on each coordinate. `theorem11_fixed` accepts any given table satisfying the original bottleneck specification. The map is chosen before the quantifiers over cuts, segments, parameters and points.

**Scope.** The proof covers the simultaneous extension theorem. The network argument in Section 7 and the proposed deduction of the Gilbert–Pollak inequality require their own verification.

## Check the result

The original declaration starts with an uppercase `T`. The proof starts with a lowercase `t`. These examples compile with only the proof entry point imported.

```lean
import Theorem11Proof
open UltrametricPotentials

example : Theorem11 := theorem11

example : Theorem11 :=
  Hull.theorem11_iff_collinear_hull.mpr Collinear.task_E7

example {n : ℕ} (hn : 2 ≤ n) (p : Sites n) (hp : Function.Injective p) :
    ∃ b, IsBottleneck p b ∧ ∃ φ : Coordinates n,
      Continuous φ ∧ (∀ x i, 0 ≤ φ x i) ∧ (∀ x, ∑ i, φ x i = 1) ∧
      (∀ i, φ (p i) = vertex i) ∧
      (∀ i j, i ≠ j → euclidean (p i) (p j) = b i j →
        ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ k,
          φ (interpolate (p i) (p j) t) k = (1-t)*vertex i k + t*vertex j k) ∧
      (∀ (D : Cut n) (x y : Plane),
        |potential b φ D x - potential b φ D y| ≤ (2 / Real.sqrt 3) * euclidean x y) :=
  theorem11_explicit hn hp

#print axioms UltrametricPotentials.theorem11
```

## Proof of Task E7

### 1. Identify the consecutive gaps

A gap joins two distinct sites with no site in the open segment between them. E1 already rules out an intervening site on an eligible edge. For the converse, give the endpoints of a gap $ij$ line parameters $0$ and $1$. This parametrization works for any orientation of the line. Every site has parameter at most $0$ or at least $1$. Cut the sites at parameter $0$. For any pair $u,v$ crossing this cut in increasing order,

$$
\|p_u-p_v\|_2^2=(t_v-t_u)^2\|p_i-p_j\|_2^2\ge\|p_i-p_j\|_2^2.
$$

Thus $ij$ is a shortest pair across that cut. The E1 cut criterion gives eligibility. Lean proves both implications in `Collinear.eligible_iff_gap`.

### 2. Cover the entire hull

Take a pair of sites at maximum distance. Collinearity and the two distance bounds for every third site put it on the segment between this pair. By convexity this segment is exactly the hull.

Parametrize the extreme sites by $0$ and $1$. For a point with parameter $r<1$, the cut between sites with parameter at most $r$ and those above $r$ is nontrivial. An eligible edge crossing it contains the point. At $r=1$ use the strict lower cut instead. This argument covers the two endpoints and allows arbitrary index order and unequal gap lengths.

### 3. Use common probability coordinates

At a point $(1-t)p_i+tp_j$ on a gap, assign $(1-t)e_i+te_j$. Two descriptions give the same vector. Reversing the ordered edge replaces $t$ by $1-t$. Distinct unordered eligible edges can meet only at a common endpoint, where either description gives the corresponding unit vector. The weights are nonnegative and sum to one. The imposed traces determine the entire map on the hull uniquely.

### 4. The optimal constant on a line is one

On each gap the earlier tight-segment theorem gives the exact identity

$$
\|\phi(x)-\phi(y)\|_{\mathrm{cut},b}=\|x-y\|_2.
$$

The gaps form a finite closed cover of the hull. E5's `Hull.segment_bound` propagates the estimate across all intervening gaps with constant one. Composing with the nonexpanding nearest-point projection from E6 gives a map on the whole plane. For every cut simultaneously,

$$
|F_D(x)-F_D(y)|\le\|\phi(x)-\phi(y)\|_{\mathrm{cut},b}\le\|x-y\|_2 .
$$

For each gap a single separating cut attains equality for every pair of points on that gap. This stronger statement is `Collinear.gap_saturation`. The cut witnessing equality may depend on the gap.

### 5. Close the original goal

`Collinear.task_E7` has exactly the type `Hull.CollinearHull`. The theorem `Hull.theorem11_iff_collinear_hull` already incorporates the noncollinear plane proof and the projection step. Applying its reverse implication proves `Theorem11` without additional hypotheses. The original squared estimate and the ordinary $2/\sqrt3$ estimate are related by `cut_bound_iff`.

## Concrete checks

- **Two sites.** `Collinear.two_sites` uses the proved theorem for an arbitrary injective placement of two sites. It verifies eligibility and the prescribed vector on the whole segment.
- **Vertical line with unequal gaps.** The labels $0,1,2$ occupy $(2,1),(2,4),(2,-1)$ in that order. The consecutive gaps are $20$ and $01$. The pair $21$ skips an interior site and is ineligible. `Collinear.vertical_extension` checks the middle vertex, the exterior point $(7,5/2)$, and every cut bound for the same map. The exterior point receives $(e_0+e_1)/2$.

## Files and verification

| Source | Contents |
|---|---|
| `Theorem11.lean`, `Checks.lean`, `Comparison.lean` | Original target, threshold characterization, equivalent distance units |
| `ProjectionExtension.lean` | Noncollinear result and exact E6 reduction |
| `LineGaps.lean`, `LineCover.lean` | Eligibility, extreme sites, closed gap cover |
| `LineValues.lean`, `LineBounds.lean` | Interpolation, compatibility, isometry and hull estimate |
| `LineExtension.lean` | E7, full-plane bound of one and equality on each gap |
| `Theorem11Proof.lean` | Main proof, fixed-table and expanded forms |
| `LineChecks.lean`, `LineAudit.lean` | Examples, printed statements and axiom checks |

Run the following in the extracted `UltrametricPotentials` directory with the pinned Lean and Mathlib versions.

```sh
lake update
lake build
lake env lean -DwarningAsError=true LineAudit.lean
lake env bash verification/replay.sh
```

Theorem 1.1 uses only `propext`, `Classical.choice` and `Quot.sound` in its axiom report. The guide's example is checked by Lean. The three original specification files match the first specification archive byte for byte. The SHA-256 digest of `Theorem11.lean` is `cd7fd9d57774153328e5f66039a63159e40bb4a8784703ac46cb2637585a6c6b`.

The isolated build compared 301 E6 source modules and 26 audit modules with the archived and previously checked baseline. It reused compiled dependencies and rebuilt 11 relevant earlier modules, all seven new modules and the new audit. The two runs of the audit gave identical reports. This release adds 47 audited declarations, including 42 theorems. Across all releases, 27 reports cover 2,385 distinct audited declarations.

The supplementary Lean kernel replay passed for 5,364 distinct constants across 308 project modules, using the imported Lean and Mathlib environment. The replay excluded 882 unsafe or partial entries. It rejects project axioms and direct references to `sorryAx`. See `line-audit-output.txt` and `verification/kernel-replay.txt` for the results. This check uses Lean's own kernel. Independent review of the mathematical specification remains worthwhile.
