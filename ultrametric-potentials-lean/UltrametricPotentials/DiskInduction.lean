import ProductPullback
/-!
# Disk consequences of the weighted product

Close the positive disk induction and then apply the reduction of
Section 5.1 to the full size. These statements use the intrinsic metric
quotient of the given pattern and placement.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset Filter Topology
open scoped Classical

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {X : Model n}
  {z : Presentation n}

/-- Induction on the last index. The labels and the input disk vary
inside the induction, but the label metric is fixed. -/
theorem positive_disk_coordinates
    (lower : ∀ x y, costs D lab x y ≤ cornerDist X.pattern.faces n X.p x.val y.val) :
    ∃ φ, CoordinateMap X D lab φ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have smaller : SmallerCoordinates n D := by
      intro m lt M labels ok
      exact ih m lt (X := M) (lab := labels) ok
    obtain ⟨A,G,_,h⟩ := product_step lower smaller
    exact ⟨A.blendMap ∘ G,h⟩

theorem all_smaller (n : ℕ) (D : LabelMetric q) : SmallerCoordinates n D :=
  fun _ _ _ _ lower => positive_disk_coordinates lower

/-- Transfer to the weakly oriented case via the checked reduction.
Here the positive case can be used even at the original size. -/
theorem disk_solution (ok : Oriented T.faces p)
    (lower : ∀ x y, costs D lab x y ≤ cornerDist T.faces n p x.val y.val) :
    Solution T p (targets D lab) (costs D lab) diskK (MassVector.affine D) := by
  refine section_5_1_disk (MassVector.affine D) ok diskK_pos.le lower
    (fun _ _ => D.ultra.symm _ _) (fun a b c => D.ultra.tri (lab a) (lab c) (lab b))
    (cost_span D lab) ?_
  intro m _ U ι good h
  let M := Model.mk U (place p ∘ ι) good
  let labels : Fin (m+1) → Fin q := fun a => lab (ι a.val)
  obtain ⟨_,e⟩ := positive_disk_coordinates (X := M) (D := D) (lab := labels)
    (fun a b => h _ (Nat.le_of_lt_succ a.isLt) _ (Nat.le_of_lt_succ b.isLt))
  exact (solution_iff (M:=M)).mpr ⟨_,e.realizes⟩

def tightRim (T : Pattern n) (p : Config) (D : LabelMetric q) (lab : Fin (n+1) → Fin q) :
    Set (ℕ × ℕ) :=
  {r | RimSide n r.1 r.2 ∧ cornerDist T.faces n p r.1 r.2 = occurrenceCosts D lab r.1 r.2}

/-- Disk form for a numbered presentation, including flat and collapsed
faces. One map supplies all corners, tight side parameters and cuts. -/
theorem disk_coordinates (ok : Oriented T.faces p)
    (lower : ∀ x y, costs D lab x y ≤ cornerDist T.faces n p x.val y.val) :
    ∃ φ : T.boundary.Space p → Weights q,
      QuotientWeights T D lab (tightRim T p D lab) p φ ∧ Continuous φ ∧
      ∀ x y, cutNorm D.table (φ x - φ y) ≤ (2 / Real.sqrt 3) * dist x y := by
  obtain ⟨f,lip,mark,side⟩ := disk_solution ok lower
  have h : QuotientCoordinates T D lab (tightRim T p D lab) p f :=
    ⟨lip,mark,fun i j s m => side i j s m.2⟩
  exact ⟨_,h.toWeights,h.toWeights.continuous,h.toWeights.bound⟩

end UltrametricPotentials.Moments.Flip
