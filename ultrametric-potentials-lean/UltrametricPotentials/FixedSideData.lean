import SimplexProducts
import SelectedCoordinates

/-!
# Draft 7, Section 6.1. Fixed points and fixed trace data

For a given pattern the parameterized side points live on its abstract
faces before metric identification. They are independent of the placement.
The input disk and a candidate disk may have different triangulations.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Perturb Vary Collapse Present Reduce Realize Finset Filter Topology

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {J : Set (ℕ × ℕ)}

/-- This point remains defined even when the whole side is collapsed. -/
theorem rim_in_domain (T : Pattern n) (s : RimSide n i j)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : edgePoint i j t ∈ domain T.faces := by
  rcases s with ⟨rfl, hi⟩ | ⟨rfl, rfl⟩
  · obtain ⟨A, m, a, b⟩ := T.boundary.successive i hi
    exact ⟨A, m, enlarge (edge_point (Nat.ne_of_lt (Nat.lt_succ_self i)) ht) (pair_subset a b)⟩
  obtain ⟨A, m, a, b⟩ := T.split.base T.size
  exact ⟨A, m, enlarge (edge_point T.boundary.size.ne' ht) (pair_subset b a)⟩

def rimPoint (T : Pattern n) (s : RimSide n i j) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : Point T.faces :=
  ⟨edgePoint i j t, rim_in_domain T s ht⟩

theorem rimPoint_start (T : Pattern n) (s : RimSide n i j) (hi : i ≤ n) :
    rimPoint T s (show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩) =
      T.boundary.vertex hi := by
  apply Subtype.ext
  change edgePoint i j 0 = corner i
  funext k
  simp [edgePoint]

theorem rimPoint_end (T : Pattern n) (s : RimSide n i j) (hj : j ≤ n) :
    rimPoint T s (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩) =
      T.boundary.vertex hj := by
  apply Subtype.ext
  change edgePoint i j 1 = corner j
  funext k
  simp [edgePoint]

/-- The directed sides tight in the fixed input X. The last to first
side appears as (n,0). There is no dependence on a varying placement. -/
def inputSides (X : Model n) (D : LabelMetric q) (lab : Fin (n+1) → Fin q) :
    Set (ℕ × ℕ) :=
  {e | RimSide n e.1 e.2 ∧
    cornerDist X.pattern.faces n X.p e.1 e.2 = occurrenceCosts D lab e.1 e.2}

/-- Maps into the original metric simplex, on the fixed abstract faces. -/
abbrev FaceField (T : Pattern n) (D : LabelMetric q) := Point T.faces → MassVector D

/-- All placement and map variables have a single product topology. -/
abbrev FieldPair (T : Pattern n) (D : LabelMetric q) := Config × FaceField T D

/-- The three map constraints. Probability and total mass are part of the
target type. J is fixed before the placement and the field are chosen. -/
structure AbstractCoordinates (T : Pattern n) (D : LabelMetric q)
    (lab : Fin (n+1) → Fin q) (J : Set (ℕ × ℕ)) (p : Config) (F : FaceField T D) : Prop where
  lip : ∀ x y, dist (F x) (F y) ≤ diskK * diskDist T.faces n p x y
  mark : ∀ i (hi : i ≤ n), F (T.boundary.vertex hi) = targets D lab (index n i)
  trace : ∀ i j (s : RimSide n i j), (i,j) ∈ J →
    ∀ t (ht : t ∈ Set.Icc (0:ℝ) 1), F (rimPoint T s ht) =
      MassVector.blend (targets D lab (index n i)) (targets D lab (index n j)) t

/-- Pairs in the compact placement family, with the specified map data. -/
def fieldPairs (T : Pattern n) (D : LabelMetric q) (lab : Fin (n+1) → Fin q)
    (cap : Moments.Table) (J : Set (ℕ × ℕ)) : Set (FieldPair T D) :=
  {z | z.1 ∈ Present.slice T (occurrenceCosts D lab) cap ∧
    AbstractCoordinates T D lab J z.1 z.2}

end UltrametricPotentials.Moments.Flip
