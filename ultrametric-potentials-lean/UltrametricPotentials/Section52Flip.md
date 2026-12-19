# Draft 5, Section 5.2 · Flipping a diagonal at a downward bend

**Task A is verified in Lean.** Given two positive triangles sharing an edge, a strict downward change of the interpolated absolute height along a transverse line guarantees that the alternate diagonal is legal. It preserves the intrinsic metric and strictly lowers the potential. This is a proposed replacement for part of the cutting argument on page 12.

The entry points are [`task_A`, `task_A_realized` and `task_A_disk`](FlipCriterion.lean) in the namespace `UltrametricPotentials.Moments.Flip`.

## Statement

Fix a target chord with developed endpoints $I,J$. Write $[XYZ]=\det(Y-X,Z-X)$ for signed double area. Define $h(X)=[IJX]$, $w_X=|h(X)|$, and use **ordinary area** in the sum

$$
 \Phi(T)=\sum_{XYZ\in T}\frac{|[XYZ]|}{2}(w_X+w_Y+w_Z).
$$

Let the original ordered triangles be $ABC$ and $ADB$. Assume $[ABC]>0$ and $[ADB]>0$. The two planar triangles occupy opposite sides of $AB$. Write $L_1,L_2$ for the affine interpolants of the three weights on $ABC,ADB$, respectively, continued to the entire plane. They agree on the line $AB$.

For $X_r=(1-r)I+rJ$, take $s<t<u$ with $[BAX_t]=0$ and $[BAX_u]>0$. The orientation puts $X_u$ on the side of $D$. The strict downward bend is

$$
 \frac{L_2(X_u)-L_2(X_t)}{u-t}
 <
 \frac{L_1(X_t)-L_1(X_s)}{t-s}.
$$

This is the predicate `Downward`. For an actual crossing one uses adjacent portions of the chord in the two material triangles. The local test only needs the displayed conditions because the affine extensions have constant slopes. It does not require a separate hypothesis that the original patch is convex.

**Conclusion.** The quadrilateral in boundary order $A,D,B,C$ is strictly convex. Its two diagonals meet in their relative interiors. Replacing $AB$ by $CD$ gives the positive ordered triangles $DCA,DBC$. The decrease is exactly

$$
 \boxed{\Phi(T)-\Phi(T')=\frac{[ABC]}{2}\big(L_1(D)-w_D\big)>0.}
$$

## Proof of the local criterion

Write $P=[ABC]$, $Q=[ADB]$, $R=[DCA]$, $S=[DBC]$. Only $P,Q$ are known to be positive initially. By the determinant identities in [FlipWeights](FlipWeights.lean),

$$
 P+Q=R+S,\qquad S h(A)+R h(B)=Q h(C)+P h(D).
$$

**Step 1. The slope comparison determines a sign.** Subtracting the two affine functions gives
$$
 Q(L_1(X)-L_2(X))=[BAX]\big(L_1(D)-w_D\big).
$$
Both sides vanish on $AB$ and agree at $D$. The slope inequality gives $L_1(X_u)>L_2(X_u)$, hence $L_1(D)>w_D$. By barycentric interpolation the signed expression
$$
 E=S w_A+R w_B-Q w_C-P w_D=P\big(L_1(D)-w_D\big)
$$
is positive. See [FlipBend](FlipBend.lean).

**Step 2. Both new areas are positive.** The signed identity and the triangle inequality give
$$
 |S h(A)+R h(B)|\le Q w_C+P w_D<S w_A+R w_B.
$$
If $S\le0$, choose a sign $\sigma\in\{-1,1\}$ with $\sigma h(B)=w_B$. Then the left side is at least $\sigma(S h(A)+R h(B))\ge S w_A+R w_B$, a contradiction. Exchanging $A,B$ and $S,R$ gives $R>0$ as well. The function `convex_of_defect` proves this before any unsigned replacement area is used.

**Step 3. The potential decreases.** With $P,Q,R,S>0$, expanding the two triangle sums and using $P+Q=R+S$ gives $2(\Phi(T)-\Phi(T'))=E$. All faces attached to the four outside edges cancel. The identity for the whole recursive disk is [`phi_difference`](FlipDisk.lean).

## Geometry and intrinsic distances

[FlipGeometry](FlipGeometry.lean) characterizes the patch by the four closed half-planes of its outer edges. The two triangulations cover the same set. A segment joining points in opposite triangles meets the common diagonal and splits there with exactly the original length.

[FlipWalk](FlipWalk.lean) uses this fact in both directions. A step within the patch can be carried out using either triangulation, possibly with one subdivision. Every finite walk cost remains attainable. All unrelated cells are left in place. [FlipRealized](FlipRealized.lean) applies the result to the original metric quotient from [positive realization](PositiveRealization.md). New triangles are restricted to the union of the two old material tiles. Other sheets that cover the same planar region are unaffected. Equality of the new walk distance with the old intrinsic distance holds for every pair of points.

For the recursive disk, [FlipDisk](FlipDisk.lean) preserves positivity, size, cyclic boundary order up to rotation, and solvability for arbitrary outside trace tests and any metric target. Short maps agreeing on the old diagonal paste to a short map on the convex patch. Restricting to the two new faces proves one implication, and the reverse flip gives the other.

## Why the slope test is needed

Take $A=(-1,0)$, $B=(1,0)$, $C=(r,1)$, $D=(-r,-1)$ and the vertical line through $I=(0,1), J=(0,-1)$. The four ordered areas are positive for every $r$. The old diagonal always crosses the line at its midpoint. Lean checks the exact formulas
$\Phi_{\rm old}=8+4|r|$ and $\Phi_{\rm new}=4+8|r|$ for this patch.

| $r$ | Before | After | Result |
|---|---:|---:|---|
| 0 | 8 | 4 | Strict decrease |
| 1 | 12 | 12 | Equality |
| 3 | 20 | 28 | Strict increase |

For $r=3$ the samples at $7/16,1/2,9/16$ belong to the incoming triangle, common edge and outgoing triangle, respectively. The slope change is upward. These are local line tests. The target endpoints need not be vertices of this two-face patch. See [FlipExamples](FlipExamples.lean).

## Scope and next step

[FlipDescent](FlipDescent.lean) proves that, with a fixed placement of a finite set of corner symbols and fixed $I,J$, no infinite strictly decreasing chain of these moves exists. A reachable minimum has no exposed downward bend. Changes of the distinguished cut leave the potential unchanged. Finiteness of the fixed-size disk family is essential to this argument.

**Task B is now verified.** The [insertion proof](Section52B.md) constructs the finite sequence of crossings, exposes a decreasing flip and proves insertion at a reachable minimum. The remaining manuscript step is to split the disk at a tight inserted edge and glue the smaller solutions.

## Reproduction

Follow the [build instructions](README.md). Run `lake env lean FlipAudit.lean` to print the principal signatures and axiom dependencies of all 71 new theorems. The captured report is `flip-audit-output.txt`. The following examples were checked with Lean 4.19.0.

```lean
import FlipDescent
import FlipExamples
open UltrametricPotentials UltrametricPotentials.Moments
open UltrametricPotentials.Moments.Flip

example {i j a b c d : Plane} {s t u : ℝ}
    (p : PairPos a b c d) (h : Downward i j a b c d s t u) :
    ConvexQuad a b c d ∧
      pairCost (height i j) d c a b < pairCost (height i j) a b c d :=
  ⟨(task_A p h).1,(task_A p h).2.2.2.2⟩

example {n a b c d : ℕ} {i j : Plane} {s t u : ℝ} (M : Realize.Model n)
    (m : ({a,b,c} : Finset ℕ) ∈ M.pattern.faces)
    (k : ({a,d,b} : Finset ℕ) ∈ M.pattern.faces)
    (p : PairPos (M.p a) (M.p b) (M.p c) (M.p d))
    (h : Downward i j (M.p a) (M.p b) (M.p c) (M.p d) s t u)
    (x y : M.Space) : Vary.travel (newCells M a b c d) M.dev x y = dist x y :=
  (task_A_realized M m k p h).2.2 x y

example : pairCost Flip.Check.W Flip.Check.A Flip.Check.B (Flip.Check.C 3) (Flip.Check.D 3) = 20 :=
  Flip.Check.increasing.1
```
