import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Simultaneous Lipschitz Extension of Ultrametric Potentials
Draft 2, Theorem 1.1. The target is stated as a proposition.

The distance comparisons use squared Euclidean distances. The bottleneck
table and signed potentials use ordinary length units. See Checks.lean for derived facts about the specification.
-/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials

abbrev Plane := ℝ × ℝ
abbrev Sites (n : ℕ) := Fin n → Plane
abbrev Table (n : ℕ) := Fin n → Fin n → ℝ
abbrev Coordinates (n : ℕ) := Plane → Fin n → ℝ

variable {n : ℕ}

/-- We explicitly use the Euclidean formula throughout. -/
def distSq (x y : Plane) : ℝ :=
  (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2

def interpolate (x y : Plane) (t : ℝ) : Plane :=
  ((1 - t) * x.1 + t * y.1, (1 - t) * x.2 + t * y.2)

/-- A finite chain of site indices. Every step has squared length at most s.
The empty chain connects i to itself. -/
def Reach (p : Sites n) (s : ℝ) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (fun i j => distSq (p i) (p j) ≤ s)

/-- The threshold characterization of the min-max in (1.1).
For each pair the set of feasible squared thresholds is exactly [b², ∞). -/
structure IsBottleneck (p : Sites n) (b : Table n) : Prop where
  nonneg : ∀ i j, 0 ≤ b i j
  threshold : ∀ (i j : Fin n) (s : ℝ), 0 ≤ s → ((b i j) ^ 2 ≤ s ↔ Reach p s i j)

/-- All eligible pairs, including all ties across different minimum spanning trees. -/
def Eligible (p : Sites n) (b : Table n) (i j : Fin n) : Prop :=
  i ≠ j ∧ distSq (p i) (p j) = (b i j) ^ 2

/-- A nonempty proper subset of the labels. -/
structure Cut (n : ℕ) where
  side : Finset (Fin n)
  inside : side.Nonempty
  outside : (sideᶜ).Nonempty

/-- The two signs and the factor 1/2 from (1.1).
Both finite minima carry proofs that the sets are nonempty. -/
def signed (b : Table n) (D : Cut n) (i : Fin n) : ℝ :=
  if i ∈ D.side then
    ((D.sideᶜ).image (b i)).min' (D.outside.image (b i)) / 2
  else
    -((D.side.image (b i)).min' (D.inside.image (b i))) / 2

def vertex (i k : Fin n) : ℝ := if k = i then 1 else 0

/-- The function F_D from (1.2) is determined by one field of coordinates. -/
def potential (b : Table n) (φ : Coordinates n) (D : Cut n) (x : Plane) : ℝ :=
  ∑ i, signed b D i * φ x i

/-- Coordinatewise continuity is equivalent to continuity into the finite simplex. -/
def ContinuousCoordinates (φ : Coordinates n) : Prop :=
  ∀ (x : Plane) (i : Fin n) (ε : ℝ), 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : Plane, distSq x y < δ ^ 2 → |φ y i - φ x i| < ε

/-- The complete specification for a single candidate map φ. -/
structure IsExtension (p : Sites n) (b : Table n) (φ : Coordinates n) : Prop where
  continuous : ContinuousCoordinates φ
  nonneg : ∀ x i, 0 ≤ φ x i
  sum_one : ∀ x, (∑ i, φ x i) = 1
  at_site : ∀ i k, φ (p i) k = vertex i k
  on_segment : ∀ i j, Eligible p b i j →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ k,
      φ (interpolate (p i) (p j) t) k = (1 - t) * vertex i k + t * vertex j k
  /-- Equivalent to |F_D(x) - F_D(y)| ≤ (2 / √3) ‖x - y‖₂. -/
  cut_bound : ∀ (D : Cut n) (x y : Plane),
    3 * (potential b φ D x - potential b φ D y) ^ 2 ≤ 4 * distSq x y

/-- Draft 2, Theorem 1.1. Existence of b is part of the conclusion.
The existential φ is outside every cut, edge, parameter and point quantifier. -/
def Theorem11 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ p : Sites n, Function.Injective p →
    ∃ b : Table n, IsBottleneck p b ∧ ∃ φ : Coordinates n, IsExtension p b φ

end UltrametricPotentials
