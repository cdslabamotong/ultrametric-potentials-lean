import FieldWeights

/-!
# Pointwise limits with varying placements

The filter is arbitrary and nontrivial. In the real-coordinate statement,
the limiting array need not be known to be simplex-valued in advance.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Perturb Vary Collapse Present Reduce Realize Finset Filter Topology

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {J : Set (ℕ × ℕ)}
variable {ι : Type*} {l : Filter ι} [l.NeBot] {P : ι → Config} {cap : Moments.Table}

theorem AbstractCoordinates.of_tendsto {U : ι → FaceField T D} {F : FaceField T D}
    (hp : Tendsto P l (𝓝 p))
    (hu : ∀ x k, Tendsto (fun a => (U a x).weights k) l (𝓝 ((F x).weights k)))
    (h : ∀ᶠ a in l, AbstractCoordinates T D lab J (P a) (U a)) :
    AbstractCoordinates T D lab J p F :=
  (abstractCoordinates_closed T D lab J).mem_of_tendsto
    (hp.prodMk_nhds (MassVector.maps_tendsto_iff.mpr hu)) h

theorem fieldPairs_limit {U : ι → FaceField T D} {F : FaceField T D}
    (hp : Tendsto P l (𝓝 p))
    (hu : ∀ x k, Tendsto (fun a => (U a x).weights k) l (𝓝 ((F x).weights k)))
    (h : ∀ᶠ a in l, (P a, U a) ∈ fieldPairs T D lab cap J) :
    (p, F) ∈ fieldPairs T D lab cap J :=
  (task_A2 T D lab cap J).mem_of_tendsto
    (hp.prodMk_nhds (MassVector.maps_tendsto_iff.mpr hu)) h

/-- No uniform or sequential convergence hypothesis is needed. -/
theorem task_A2_pointwise {U : ι → Point T.faces → Weights q} {φ : Point T.faces → Weights q}
    (hp : Tendsto P l (𝓝 p))
    (hu : ∀ x k, Tendsto (fun a => U a x k) l (𝓝 (φ x k)))
    (h : ∀ᶠ a in l, P a ∈ Present.slice T (occurrenceCosts D lab) cap ∧
      FaceWeights T D lab J (P a) (U a)) :
    p ∈ Present.slice T (occurrenceCosts D lab) cap ∧ FaceWeights T D lab J p φ := by
  have hU : Tendsto U l (𝓝 φ) :=
    tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr (hu x)
  exact (weightPairs_closed T D lab cap J).mem_of_tendsto (hp.prodMk_nhds hU) h

/-- At a collapse the limiting field must identify the two abstract points. -/
theorem AbstractCoordinates.eq_of_zero {F : FaceField T D}
    (h : AbstractCoordinates T D lab J p F) {x y : Point T.faces}
    (e : diskDist T.faces n p x y = 0) : F x = F y := by
  have a := h.lip x y
  rw [e, mul_zero] at a
  exact dist_eq_zero.mp (le_antisymm a dist_nonneg)

theorem FaceWeights.eq_of_zero {φ : Point T.faces → Weights q}
    (h : FaceWeights T D lab J p φ) {x y : Point T.faces}
    (e : diskDist T.faces n p x y = 0) : φ x = φ y :=
  congrArg MassVector.weights (h.toAbstract.eq_of_zero e)

end UltrametricPotentials.Moments.Flip
