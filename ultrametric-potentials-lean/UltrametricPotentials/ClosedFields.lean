import FixedSideData

/-!
# Draft 7, Section 6.1. Closed constraints in the pointwise topology

Each test evaluates the map only at fixed abstract points. The disk
pseudodistance varies with the placement, including at zero-area faces.
Arbitrary intersections handle all pairs and all real side parameters.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Perturb Vary Collapse Present Reduce Realize Finset Filter Topology

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {J : Set (ℕ × ℕ)}
variable {cap : Moments.Table}

theorem closed_forall_test {X : Type*} [TopologicalSpace X] {ι : Sort*} {P : ι → X → Prop}
    (h : ∀ i, IsClosed {z | P i z}) : IsClosed {z | ∀ i, P i z} := by
  rw [Set.setOf_forall]
  exact isClosed_iInter h

theorem closed_distance_test (T : Pattern n) (D : LabelMetric q) (x y : Point T.faces) :
    IsClosed {z : FieldPair T D | dist (z.2 x) (z.2 y) ≤ diskK * diskDist T.faces n z.1 x y} := by
  have a : Continuous (fun z : FieldPair T D => dist (z.2 x) (z.2 y)) :=
    (MassVector.continuous_eval_distance D x y).comp continuous_snd
  have b : Continuous (fun z : FieldPair T D => diskDist T.faces n z.1 x y) :=
    (disk_uniformContinuous T.boundary x y).continuous.comp continuous_fst
  exact isClosed_le a (continuous_const.mul b)

theorem closed_value_test (T : Pattern n) (D : LabelMetric q) (x : Point T.faces)
    (v : MassVector D) : IsClosed {z : FieldPair T D | z.2 x = v} := by
  have c : Continuous (fun z : FieldPair T D => z.2 x) :=
    (continuous_apply x).comp continuous_snd
  exact isClosed_eq c continuous_const

/-- No admissibility or orientation condition is needed for map closedness. -/
theorem abstractCoordinates_closed (T : Pattern n) (D : LabelMetric q)
    (lab : Fin (n+1) → Fin q) (J : Set (ℕ × ℕ)) :
    IsClosed {z : FieldPair T D | AbstractCoordinates T D lab J z.1 z.2} := by
  have split (z : FieldPair T D) : AbstractCoordinates T D lab J z.1 z.2 ↔
      (∀ x y, dist (z.2 x) (z.2 y) ≤ diskK * diskDist T.faces n z.1 x y) ∧
      (∀ i (hi : i ≤ n), z.2 (T.boundary.vertex hi) = targets D lab (index n i)) ∧
      (∀ i j (s : RimSide n i j), (i,j) ∈ J →
        ∀ t (ht : t ∈ Set.Icc (0:ℝ) 1), z.2 (rimPoint T s ht) =
          MassVector.blend (targets D lab (index n i)) (targets D lab (index n j)) t) :=
    ⟨fun h => ⟨h.lip, h.mark, h.trace⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  simp only [split, Set.setOf_and]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact closed_forall_test fun x => closed_forall_test fun y => closed_distance_test T D x y
  · exact closed_forall_test fun i => closed_forall_test fun hi =>
      closed_value_test T D (T.boundary.vertex hi) (targets D lab (index n i))
  exact closed_forall_test fun i => closed_forall_test fun j => closed_forall_test fun s =>
    closed_forall_test fun _ => closed_forall_test fun t => closed_forall_test fun ht =>
      closed_value_test T D (rimPoint T s ht)
        (MassVector.blend (targets D lab (index n i)) (targets D lab (index n j)) t)

/-- Task A2. The admissible placements and their constrained fields form
a closed set in the full product, with J held fixed. -/
theorem task_A2 (T : Pattern n) (D : LabelMetric q) (lab : Fin (n+1) → Fin q)
    (cap : Moments.Table) (J : Set (ℕ × ℕ)) :
    IsClosed (fieldPairs T D lab cap J) := by
  unfold fieldPairs
  rw [Set.setOf_and]
  exact ((fixed_compact T (occurrenceCosts D lab) cap).isClosed.preimage continuous_fst).inter
    (abstractCoordinates_closed T D lab J)

/-- A1 and A2 together, still on the fixed faces before quotient descent. -/
theorem fieldPairs_compact (T : Pattern n) (D : LabelMetric q) (lab : Fin (n+1) → Fin q)
    (cap : Moments.Table) (J : Set (ℕ × ℕ)) :
    IsCompact (fieldPairs T D lab cap J) :=
  (fixed_ambient_compact D T (occurrenceCosts D lab) cap).of_isClosed_subset
    (task_A2 T D lab cap J) (fun _ h => ⟨h.1, Set.mem_univ _⟩)

end UltrametricPotentials.Moments.Flip
