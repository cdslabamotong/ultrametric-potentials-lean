import QuotientWeights

/-!
# Draft 7, Section 6.1. Limits on varying metric quotients

Compare maps on different quotient spaces by evaluating them at the
projections of each fixed abstract point. The real limit array is
arbitrary at the outset. A2 supplies all probability and metric data.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Perturb Vary Collapse Present Reduce Realize Finset Filter Topology

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {J : Set (ℕ × ℕ)}

variable {ι : Type*} {l : Filter ι} [l.NeBot] {P : ι → Config} {cap : Moments.Table}
  {φ : Point T.faces → Weights q}

/-- The full limit on the intrinsic disk, starting with pulled-back weights. -/
theorem task_A3_limit {U : ι → Point T.faces → Weights q}
    (hp : Tendsto P l (𝓝 p))
    (hu : ∀ x k, Tendsto (fun a => U a x k) l (𝓝 (φ x k)))
    (h : ∀ᶠ a in l, P a ∈ Present.slice T (occurrenceCosts D lab) cap ∧
      FaceWeights T D lab J (P a) (U a)) :
    p ∈ Present.slice T (occurrenceCosts D lab) cap ∧
      ∃! ψ : T.boundary.Space p → Weights q, QuotientWeights T D lab J p ψ ∧
        (∀ x, ψ (T.boundary.project p x) = φ x) ∧ Continuous ψ ∧
        (∀ z w, cutNorm D.table (ψ z - ψ w) ≤ diskK * dist z w) ∧
        (∀ x k, Tendsto (fun a => U a x k) l (𝓝 (ψ (T.boundary.project p x) k))) := by
  obtain ⟨ok, hf⟩ := task_A2_pointwise hp hu h
  refine ⟨ok, hf.descend, ⟨hf.descends, hf.descend_project, hf.descends.continuous,
    hf.descends.bound, hu⟩, ?_⟩
  exact fun _ h' => quotient_ext (T:=T) (p:=p) h'.2.1

/-- In particular the approximants themselves can be genuine quotient maps.
Uniqueness here is determined just by the scalar limits at projected points. -/
theorem task_A3_varying {U : ∀ a, T.boundary.Space (P a) → Weights q}
    (hp : Tendsto P l (𝓝 p))
    (hu : ∀ x k, Tendsto (fun a => U a (T.boundary.project (P a) x) k) l (𝓝 (φ x k)))
    (h : ∀ᶠ a in l, P a ∈ Present.slice T (occurrenceCosts D lab) cap ∧
      QuotientWeights T D lab J (P a) (U a)) :
    p ∈ Present.slice T (occurrenceCosts D lab) cap ∧
      ∃! ψ : T.boundary.Space p → Weights q, QuotientWeights T D lab J p ψ ∧
        (∀ x k, Tendsto (fun a => U a (T.boundary.project (P a) x) k) l
          (𝓝 (ψ (T.boundary.project p x) k))) := by
  obtain ⟨ok, ψ, ⟨hψ, _, _, _, hlim⟩, _⟩ := task_A3_limit (T:=T)
    (U := fun a => U a ∘ T.boundary.project (P a)) hp hu
    (h.mono fun _ ha => ⟨ha.1, ha.2.pullback⟩)
  refine ⟨ok, ψ, ⟨hψ, hlim⟩, ?_⟩
  intro g hg
  apply quotient_ext (T:=T) (p:=p)
  intro x
  funext k
  exact tendsto_nhds_unique (hg.2 x k) (hlim x k)

/-- If the prescribed sides include all currently tight sides, the map
also solves the all-tight interpolation problem from the reduction step. -/
theorem QuotientCoordinates.solution {G : T.boundary.Space p → MassVector D}
    (h : QuotientCoordinates T D lab J p G)
    (covers : ∀ i j, RimSide n i j →
      cornerDist T.faces n p i j = occurrenceCosts D lab i j → (i,j) ∈ J) :
    Solution T p (targets D lab) (costs D lab) diskK (MassVector.affine D) :=
  ⟨G, h.lip, h.mark, fun i j s e => h.trace i j s (covers i j s e)⟩

/-- The disk in the manuscript is positive at the input. The candidate
itself may have collapsed faces. Only the input prescribes the traces. -/
theorem input_descent {X : Model n} {F : FaceField T D}
    (h : (p, F) ∈ fieldPairs T D lab (inputCaps X) (inputSides X D lab)) :
    (∀ i j, (i,j) ∈ inputSides X D lab →
      cornerDist T.faces n p i j = occurrenceCosts D lab i j) ∧
    ∃! G, QuotientCoordinates T D lab (inputSides X D lab) p G ∧
      ∀ x, G (T.boundary.project p x) = F x :=
  ⟨fun _ _ m => inputSides_tight h.1.2 m, task_A3 h.2⟩

end UltrametricPotentials.Moments.Flip
