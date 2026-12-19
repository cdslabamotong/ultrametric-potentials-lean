import AngleSum
import FirstVariation
import VisibleChord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Draft 3, Lemma 5.1. Moments across a cut

The conclusion is an inequality in real radians for the sum of the
positive Euclidean triangle angles incident at each boundary occurrence.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments
open Set Intrinsic

def radians : AngleScale where
  half := Real.pi
  sin := Real.sin
  cos := Real.cos
  circle := Real.sin_sq_add_cos_sq
  cosSurj := Real.surjOn_cos
  cosInj := Real.injOn_cos
  upper := fun _ hx => Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2
  lower := by
    intro x h k
    have q := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h)
      (show x - Real.pi ≤ Real.pi from by linarith only [k])
    rw [Real.sin_sub_pi] at q
    exact neg_nonneg.mp q
  zero := Real.sin_zero
  cosAdd := Real.cos_add
  sinAdd := Real.sin_add

/-- The Euclidean minor angle is uniquely specified by its dot product
and positive oriented double area with the length product as scale. -/
theorem radians_spec {x y : Plane} (h : 0 < det x y) :
    let θ := faceAngle radians x y
    0 < θ ∧ θ < Real.pi ∧
    ∃ d : ℝ, 0 < d ∧ d^2 = Intrinsic.sq x * Intrinsic.sq y ∧
      dot x y = d * Real.cos θ ∧ det x y = d * Real.sin θ := by
  obtain ⟨angle,d,pos,c,s⟩ := faceAngle_spec radians h
  exact ⟨angle.1,angle.2,d,pos,Direction.length c s,c,s⟩

variable {X : Type*} [MetricSpace X] {n : ℕ} {C : Finset X} {v : ℕ → X}
  {F : Finset (Set X)} {D : X → Plane} {T : Triangulation (D ∘ v) n} {σ : Moments.Table}

def cornerAngle (M : Indexed D C F v T) (size : 2 ≤ n) (a : ℕ) (ha : a ≤ n) : ℝ :=
  ∑ ij ∈ fan (M.reroot size a ha) n, sector radians (D ∘ v ∘ shift n a) ij.1 ij.2

/-- Every summand is the Euclidean angle of a positively oriented face. -/
theorem incident_angle (M : Indexed D C F v T) (size : 2 ≤ n)
    (a : ℕ) (ha : a ≤ n) {i j : ℕ} (h : (i,j) ∈ fan (M.reroot size a ha) n) :
    let p := D ∘ v ∘ shift n a
    let θ := sector radians p i j
    0 < θ ∧ θ < Real.pi ∧
    ∃ d : ℝ, 0 < d ∧ d^2 = Intrinsic.sq (ray p i) * Intrinsic.sq (ray p j) ∧
      dot (ray p i) (ray p j) = d * Real.cos θ ∧
      det (ray p i) (ray p j) = d * Real.sin θ :=
  radians_spec (x := ray (D ∘ v ∘ shift n a) i) (y := ray (D ∘ v ∘ shift n a) j)
    ((M.reindexed size a ha).fan_positive (mem_fan.mp h).2)

/-- Moments across a cut. The same equilibrium stress works at every
corner. The angle is the unreduced sum, including all incident sectors. -/
theorem clear_lemma_5_1 (M : Indexed D C F v T) (size : 2 ≤ n)
    (bal : Equilibrium (D ∘ v) n σ) (law : DiagonalLaw C v n σ) :
    ∀ a, ∀ ha : a ≤ n, 0 < cornerAngle M size a ha ∧ cornerAngle M size a ha < Real.pi := by
  intro a ha
  exact (all_angles radians M size bal law a ha).1

/-- Draft 3, Lemma 5.1 with its geometric visibility condition. -/
theorem lemma_5_1 (M : Indexed D C F v T) (size : 2 ≤ n)
    (bal : Equilibrium (D ∘ v) n σ) (stress : VisibleStress D C v n σ) :
    ∀ a, ∀ ha : a ≤ n, 0 < cornerAngle M size a ha ∧ cornerAngle M size a ha < Real.pi :=
  clear_lemma_5_1 M size bal (M.visible_stress_iff.mp stress)

/-- Version for the coefficients of Section 5.2. The linear form in
Section 5.3 must vanish for all displacements. No multiplier signs
are required for this conclusion. -/
theorem routed_lemma_5_1 (M : Indexed D C F v T) (size : 2 ≤ n) {w η : Table}
    (pos : PositiveWeights n w)
    (h : Stationary (D ∘ v) n (routedStress C v n w η)) :
    ∀ a, ∀ ha : a ≤ n, 0 < cornerAngle M size a ha ∧ cornerAngle M size a ha < Real.pi := by
  apply clear_lemma_5_1 M size _ (routed_law M pos η)
  exact h.equilibrium (fun i _ j _ => routed_symm η i j)

end UltrametricPotentials.Moments
