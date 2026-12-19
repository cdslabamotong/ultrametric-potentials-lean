# Finite Wasserstein transport in Lean 4

**Draft 21 · Section 2.1 · Task B · Proposition 2.4**  
Lean 4.19.0 and Mathlib v4.19.0

**Result.** Lean has verified the minimum defining $W_{1,b}$, its metric properties on the probability simplex, its comparison with the cut norm, and both lower bounds in Proposition 2.4. A direct evaluation on three sites also gives an explicit strict gap between the metrics. See pages 6–7 for the mathematical argument and page 53 for the Lean statements.

## A three-site example that separates the two metrics

In the notation of Proposition 2.4, take $0<a<1$, $b(w,v)=a$ and $b(u,w)=b(u,v)=1$. Let $\mu=e_w$ and $\nu=(1-a)e_v+a e_u$. Every map with the prescribed traces must take these values at $w$ and $z=(1-a)v+au$. In the Lean files the indices of $u,v,w$ are $0,1,2$.

| Quantity | Exact value | When $a=1/2$ |
|---|---|---|
| $W_{1,b}(\mu,\nu)$ | $a(2-a)$ | $3/4$ |
| $N_b(\mu-\nu)$ | $a(3-a)/2$ | $5/8$ |
| $W_{1,b}(\mu,\nu)-N_b(\mu-\nu)$ | $a(1-a)/2$ | $1/8$ |
| $W_{1,b}(\mu,\nu)/\lVert w-z\rVert_2$ | $\sqrt{2-a}$ | $\sqrt{3/2}$ |

All the mass starts at $w$, which forces the transport cost. To compute the cut norm, the singleton cut $\{w\}$ attains the displayed value. Its signed potential at $w,v,u$ is respectively $a/2,-a/2,-1/2$. For an upper bound, let $g$ be any signed cut. If $g(w)=g(v)$, its contribution is at most $a$. Otherwise compatibility gives $|g(w)|\le a/2$ and $|g(w)-g(v)|\le a$. The difference $|g(w)-g(u)|$ is at most $(a+1)/2$, by compatibility when the two values differ and trivially when they agree. Therefore the contribution is at most
$$
(1-a)a + a\frac{a+1}{2}=\frac{a(3-a)}{2}.
$$

The strict difference helps explain why the cut estimate cannot by itself give the same bound for the transport metric. Already $\sqrt{3/2}>2/\sqrt3$. The quotient tends to $\sqrt2$ as $a$ decreases to zero. Lean proves the uniform lower bound by deriving a contradiction from $C^2<2$ with a specific positive choice of $a$. This is a necessary bound. The argument leaves open whether $C=\sqrt2$ always suffices.

## Proof map

All new results are in **`UltrametricPotentials.Transport`**. The checks in `CheckTransport.lean` also unfold the matrix constraints and the map hypotheses independently of the packaged statements.

| Part | File and declarations | What Lean checks |
|---|---|---|
| B1 | `TransportPlans.lean` · `independent`, `plans_nonempty`, `plans_compact`, `plans_convex` | The product coupling has both marginals. The feasible set is closed in a product of compact intervals, and convex. |
| B2 | `TransportPlans.lean` · `W1_minimum`, `W1_attained`, `W1_le_iff` | A continuous cost attains its minimum. A cost bound is equivalent to the existence of a feasible plan meeting it, including the case of equality. |
| B2 | `TransportGluing.lean` · `bridge_left`, `bridge_right`, `cost_glue`, `W1_triangle` | Optimal plans can be glued. A zero intermediate weight forces the corresponding column and row to vanish. |
| B2 | `TransportMetric.lean` · `W1_nonneg`, `W1_self`, `W1_symm`, `W1_eq_zero`, `WassersteinPoint.metric`, `W1_from_vertex` | The metric laws hold. The new metric has a separate Lean type so the manuscript’s cut metric remains available on the same weights. |
| B3 | `TransportComparison.lean` · `pairing_le_cost`, `cutNorm_le_cost`, `cutNorm_le_W1` | A 1-Lipschitz datum paired with the marginal difference is bounded in absolute value by the cost of every plan. Maximizing over signed cuts gives the desired inequality. |
| B3 | `TransportExcess.lean` · `excessPlan_mem`, `excessPlan_diag`, `W1_equidistant` | For constant off-diagonal distance $d$, an explicit feasible plan attains $W_{1,b}=N_b=d\lVert\mu-\nu\rVert_1/2$. The proof covers zero excess. |
| B4 | `TransportTraces.lean` · `W1Three_iff_coupled`, `three_lower_via_couplings`, `W1Uniform.toScalarUniform` | The earlier three-site coupling hypothesis is equivalent to the minimum-cost formulation. Averaging gives scalar extensions for all finite configurations. |
| B4 | `TransportObstruction.lean` · `sample_cost`, `sample_distance`, `sample_ratio`, `W1_three_lower`, `proposition_2_4`, `half_no_extension` | A direct transport proof checks the quotient, the obstruction already for three sites, the all-configuration result, and the failure at the cut constant. |
| Additional calculation | `TransportGap.lean` · `mix_cut`, `mix_cost`, `strict_gap`, `half_values` | The two exact values and the strict difference in the table above. |

## Exact scope

The weights are real functions on a finite label set. `Probability` reuses `MassVector.coordinates` from Draft 20. The infimum definition of `W1` is interpreted as a minimum only on probability inputs. The metric laws use the positive ultrametric hypothesis of the paper. The cut comparison uses $n\ge 2$ so that there is a nontrivial cut. For an injective configuration the existing theorem `IsBottleneck.toUltra` supplies that ultrametric hypothesis.

The probability-valued statement requires one map per configuration, with values at every site and affine traces at all parameters of every eligible segment. The map is chosen before the test pair $x,y$. No cut estimate is assumed. In the scalar statement, the extension may depend on the particular datum. The direct transport proof of `W1_lower` derives nonnegativity of the bound from the example. The joint statement of Proposition 2.4 uses the usual assumption $C\ge 0$.

## Verification record

**Kernel replay passed for 6,050 distinct constants across 346 modules.** The replay used 28 external imports, merged 11 duplicate entries and excluded 996 unsafe or partial entries. All 68 new named theorems and the metric instance passed the axiom audit. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`.

The first 337 library files and the former trace supplement match Draft 20. The recorded run recompiled the ten polygon modules, the trace supplement and the eight transport modules. It reused the original 327 compiled dependencies and the local Mathlib installation. The parent README.md gives the build commands.

## Reproduce the checks

Run these commands from the UltrametricPotentials directory after building the library.

```sh
lake env lean -DwarningAsError=true CheckTransport.lean
lake env bash verification/check.sh
```

The [verification log](verification/lean-check.txt) includes the statements, axiom dependencies and kernel replay. The source of the appendix’s direct comparison is [TransportGap.lean](TransportGap.lean). The proof on page 7 uses the cluster-partition formula to obtain the same cut norm.
