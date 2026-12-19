import SimplexCompact
import CompactPresentations

/-!
# Draft 7, Section 6.1. Consequences of simplex compactness

All maps on the fixed abstract faces carry the topology of pointwise
convergence. There is no finiteness, metrizability or first-countability
assumption on the index set of the product. The sequence result below
is only for the target itself.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Finset Filter Topology

variable {q : ℕ} {D : LabelMetric q}

open Collapse Present

namespace MassVector

theorem subsequence (u : ℕ → MassVector D) :
    ∃ x : MassVector D, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (u ∘ σ) atTop (𝓝 x) ∧
      ∀ k, Tendsto (fun a => (u (σ a)).weights k) atTop (𝓝 (x.weights k)) := by
  obtain ⟨x, _, σ, mono, h⟩ := (task_A1 D).tendsto_subseq (x := u) (fun _ => Set.mem_univ _)
  exact ⟨x, σ, mono, h, tendsto_iff_coordinates.mp h⟩

/-- Tychonoff compactness, with no restriction on the size of S. -/
theorem maps_compact (D : LabelMetric q) (S : Type*) :
    IsCompact (Set.univ : Set (S → MassVector D)) := isCompact_univ

theorem maps_tendsto_iff {S ι : Type*} {l : Filter ι}
    {f : ι → S → MassVector D} {g : S → MassVector D} :
    Tendsto f l (𝓝 g) ↔
      ∀ z k, Tendsto (fun a => (f a z).weights k) l (𝓝 ((g z).weights k)) := by
  rw [tendsto_pi_nhds]
  exact forall_congr' fun _ => tendsto_iff_coordinates

theorem continuous_eval_weight (D : LabelMetric q) {S : Type*} (x : S) (k : Fin q) :
    Continuous (fun f : S → MassVector D => (f x).weights k) :=
  (continuous_weight D k).comp (continuous_apply x)

theorem continuous_eval_distance (D : LabelMetric q) {S : Type*} (x y : S) :
    Continuous (fun f : S → MassVector D =>
      cutNorm D.table ((f x).weights - (f y).weights)) := by
  change Continuous (fun f : S → MassVector D => dist (f x) (f y))
  exact (continuous_apply x).dist (continuous_apply y)

end MassVector

/-- The compact ambient set for one fixed triangulation. The point type is
defined before quotienting, so it stays fixed when the placement collapses.
No constraints on the map have yet been imposed. -/
theorem fixed_ambient_compact {n : ℕ} (D : LabelMetric q) (T : Pattern n)
    (b cap : Moments.Table) :
    IsCompact (Present.slice T b cap ×ˢ (Set.univ : Set (Point T.faces → MassVector D))) :=
  (fixed_compact T b cap).prod (MassVector.maps_compact D _)

end UltrametricPotentials.Moments.Flip
