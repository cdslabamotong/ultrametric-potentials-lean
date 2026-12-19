# The tight triangle estimate

The main result in `TightTriangle.lean` is
`UltrametricPotentials.Tight.tight_triangle`. The proof uses the finite
ultrametric and cut norm of Section 2. It applies to arbitrary labels drawn
from the full label set and to every positive tight triangle in the plane.

## What Lean proves

A corner consists of a point in the plane and a label. The predicate
`Edge b A B` means that the Euclidean length is positive and equal to the
ultrametric distance between the two labels. The predicate `Face b A B C`
requires this on all three sides. These assumptions already imply nonzero
area. All vertex orders, both orientations, and ties in side length are allowed.

The determinant formula `barycentric A B C` produces one map for every cut.
At the point (1 − s − t) A + s B + t C its value is
(1 − s − t) e_A + s e_B + t e_C, with each unit vector indexed by its
corner's label. Here s, t ≥ 0 and s + t ≤ 1 describe the closed triangle.
The map has zero coordinates for labels absent from the triangle. All cuts
of the full label set still enter the Lipschitz estimate.

```lean
import TightTriangle
open UltrametricPotentials UltrametricPotentials.Tight

example {n : ℕ} {b : Table n} {A B C : Corner n}
    (u : PositiveUltra b) (f : Face b A B C) :
    IsTriangleMap b A B C (barycentric A B C) :=
  tight_triangle u f
```

The structure `IsTriangleMap` contains continuity, nonnegative coordinates
on the closed triangle, coordinate sum one, all vertex and side values,
affinity, support on the three labels, the simultaneous squared potential
inequalities, and the equivalent norm estimate with constant 2/√3.
The affine formula continues to satisfy the Lipschitz estimate on the
plane. Nonnegativity is only asserted on the closed triangle. Thus this
result does not construct the global probability map of Theorem 1.1.

## A shorter scalar proof

Choose a shortest side AB of length a. Ultrametricity gives AC = BC = c
with c ≥ a > 0. Set H² = c² − a²/4. For compatible scalar data write
x = g(A), y = g(B), w = g(C), U = |x − y| and V = |w − (x + y)/2|.

The key estimate, proved as `Tight.scaled_increment`, is

$$
0\le U\le a,\qquad 2aV\le c(2a-U).
$$

If x = y, the estimate follows from V ≤ c. If x ≠ y, compatibility gives
2|x|, 2|y| ≤ a. Since w differs from at least one of x and y, also 2|w| ≤ c.
Consequently

$$
2V + U \le 2|w| + |x+y| + |x-y|
        = 2|w| + 2\max(|x|,|y|) \le c+a.
$$

Multiplying by a gives the stated inequality because
c(2a − U) − a(c + a − U) = (c − a)(a − U) ≥ 0.

With q = U/a, the squared gradient now satisfies

$$
\frac{U^2}{a^2} + \frac{V^2}{H^2}
\le q^2 + \frac{(2-q)^2}{3}
= \frac{4}{3}\bigl(1-q(1-q)\bigr) \le \frac{4}{3}.
$$

This uses H² ≥ 3c²/4. The Lean proof clears positive denominators and
uses the nonnegative product U(a − U). It needs no subdivision at q = 1/2.

## Geometry and sharpness

The proof computes the squared Euclidean displacement between arbitrary
barycentric parameters. For parameter changes Δs and Δt set X = Δs + Δt/2
and Y = Δt. Squared distance is a²X² + H²Y². The scalar increment is pX + vY,
where p = y − x and v = w − (x + y)/2. The weighted Cauchy inequality
follows by expanding the square (H²pY − a²vX)². A separate verification in
`AffineGradient.lean` identifies the gradient in the original plane
coordinates through its exact increment on every pair of points.

For a unit equilateral triangle, take the cut containing only the apex.
The apex has value 1/2 and the opposite midpoint has value −1/2. Their
distance is √3/2, so any admissible constant is at least 2/√3. The Lean
example proves this lower bound even if only the apex value and the base
trace are prescribed. The barycentric map attains it.

## Where to inspect the proofs

| File | Main declarations in the Tight namespace |
| --- | --- |
| `TriangleGradient.lean` | `scaled_increment`, `gradient_certificate`, `gradient_bound` |
| `TriangleGeometry.lean` | `cyclic_order`, `Face.nondegenerate`, `Face.parametric_bound` |
| `TriangleMap.lean` | `barycentric_place`, `Face.compatible_bound`, `Face.norm_bound` |
| `TightTriangle.lean` | `tight_triangle`, `exists_triangle_map`, `bottleneck_triangle` |
| `AffineGradient.lean` | `gradient_formula`, `Face.cut_gradient` |
| `TightSegment.lean` | `Trace.isometry` |
| `TriangleSharpness.lean` | `Equilateral.sharp_constant`, `Equilateral.sharp_example` |

This section proves the single-face estimate. The [Section 4 guide](Section4.md)
covers intrinsic extension. Further work is needed for the general disk theorem.
