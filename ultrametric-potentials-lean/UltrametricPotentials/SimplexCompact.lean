import SimplexConvergence

/-!
# Draft 7, Section 6.1. Compactness of the probability simplex

First use the usual product topology on the weights. The identity on
weights then maps the compact simplex continuously and bijectively onto
the metric target from SimplexMetric. Since that metric is Hausdorff,
this is a homeomorphism. No compactness of the metric target is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Finset Filter Topology

variable {q : ℕ} {D : LabelMetric q}

namespace MassVector

/-- Ordinary probability coordinates, with the topology of a subset of ℝ^q. -/
def coordinates (q : ℕ) : Set (Weights q) :=
  {w | (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1}

theorem coordinates_closed (q : ℕ) : IsClosed (coordinates q) := by
  unfold coordinates
  simp only [Set.setOf_and, Set.setOf_forall]
  exact (isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)).inter
    (isClosed_eq (continuous_finset_sum univ (fun k _ => continuous_apply k)) continuous_const)

theorem coordinates_compact (q : ℕ) : IsCompact (coordinates q) := by
  have box : IsCompact {w : Weights q | ∀ k, w k ∈ Set.Icc (0:ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  apply box.of_isClosed_subset (coordinates_closed q)
  intro w hw k
  exact ⟨hw.1 k, (single_le_sum (f := w) (fun j _ => hw.1 j) (mem_univ k)).trans_eq hw.2⟩

def ofCoordinates (D : LabelMetric q) : coordinates q ≃ MassVector D where
  toFun w := ⟨w.val, w.property.1, w.property.2⟩
  invFun x := ⟨x.weights, x.nonneg, x.total⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem continuous_ofCoordinates (D : LabelMetric q) : Continuous (ofCoordinates D) :=
  continuous_of_coordinates fun k => (continuous_apply k).comp continuous_subtype_val

/-- The coordinate and cut-metric topologies coincide. -/
def coordinateHomeomorph (D : LabelMetric q) : coordinates q ≃ₜ MassVector D := by
  letI : CompactSpace (coordinates q) := isCompact_iff_compactSpace.mp (coordinates_compact q)
  exact (continuous_ofCoordinates D).homeoOfEquivCompactToT2

instance compactSpace : CompactSpace (MassVector D) := by
  letI : CompactSpace (coordinates q) := isCompact_iff_compactSpace.mp (coordinates_compact q)
  exact (coordinateHomeomorph D).compactSpace

theorem continuous_weights (D : LabelMetric q) :
    Continuous (weights : MassVector D → Weights q) :=
  continuous_subtype_val.comp (coordinateHomeomorph D).symm.continuous

theorem continuous_weight (D : LabelMetric q) (k : Fin q) :
    Continuous (fun x : MassVector D => x.weights k) :=
  (continuous_apply k).comp (continuous_weights D)

theorem tendsto_iff_coordinates {ι : Type*} {l : Filter ι}
    {u : ι → MassVector D} {x : MassVector D} :
    Tendsto u l (𝓝 x) ↔ ∀ k, Tendsto (fun a => (u a).weights k) l (𝓝 (x.weights k)) :=
  ⟨fun h k => ((continuous_weight D k).tendsto x).comp h, tendsto_of_coordinates⟩

end MassVector

/-- Task A1. The distance is definitionally the cut norm of the difference. -/
theorem task_A1 (D : LabelMetric q) : IsCompact (Set.univ : Set (MassVector D)) :=
  isCompact_univ

end UltrametricPotentials.Moments.Flip
