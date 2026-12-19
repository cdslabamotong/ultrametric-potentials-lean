import FieldDescent

/-!
# Draft 7, Section 6.1. One weight vector for all cuts on the quotient

The target is described by real coordinates. A single map has every
cut inequality. On a positive input disk with its own trace set the
predicate is equivalent to the previous CoordinateMap definition.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Perturb Vary Collapse Present Reduce Realize Finset Filter Topology

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {J : Set (ℕ × ℕ)}

structure QuotientWeights (T : Pattern n) (D : LabelMetric q)
    (lab : Fin (n+1) → Fin q) (J : Set (ℕ × ℕ)) (p : Config)
    (ψ : T.boundary.Space p → Weights q) : Prop where
  nonneg : ∀ x k, 0 ≤ ψ x k
  total : ∀ x, ∑ k, ψ x k = 1
  mark : ∀ i, i ≤ n → ψ (projection T.boundary p (corner i)) =
    UltrametricPotentials.vertex (lab (index n i))
  trace : ∀ i j, RimSide n i j → (i,j) ∈ J →
    ∀ t ∈ Set.Icc (0:ℝ) 1, ψ (projection T.boundary p (edgePoint i j t)) =
      lineWeights (lab (index n i)) (lab (index n j)) t
  cuts : ∀ c x y, |cutValue D c (ψ x) - cutValue D c (ψ y)| ≤ diskK * dist x y

variable {φ : Point T.faces → Weights q} {ψ : T.boundary.Space p → Weights q}

theorem QuotientWeights.pullback (h : QuotientWeights T D lab J p ψ) :
    FaceWeights T D lab J p (ψ ∘ T.boundary.project p) := by
  refine ⟨fun a => h.nonneg _, fun a => h.total _, ?_, ?_, fun c a b => h.cuts c _ _⟩
  · intro i hi
    have e := h.mark i hi
    rw [projected _ _ (T.boundary.corner_in hi)] at e
    exact e
  intro i j s m t ht
  have e := h.trace i j s m t ht
  rw [projected _ _ (rim_in_domain T s ht)] at e
  exact e

theorem QuotientCoordinates.toWeights {G : T.boundary.Space p → MassVector D}
    (h : QuotientCoordinates T D lab J p G) :
    QuotientWeights T D lab J p (fun x => (G x).weights) := by
  refine ⟨fun x => (G x).nonneg, fun x => (G x).total, ?_, ?_, ?_⟩
  · exact fun i hi => congrArg MassVector.weights (h.mark i hi)
  · intro i j s m t ht
    rw [h.trace i j s m t ht]
    exact funext (MassVector.blend_apply _ _ ht)
  intro c x y
  rw [← Real.dist_eq]
  exact (MassVector.cut_distance_le c (G x) (G y)).trans (h.lip x y)

namespace FaceWeights

def descend (h : FaceWeights T D lab J p φ) : T.boundary.Space p → Weights q :=
  fun z => (h.toAbstract.descend z).weights

theorem descend_project (h : FaceWeights T D lab J p φ) (x : Point T.faces) :
    h.descend (T.boundary.project p x) = φ x := rfl

theorem descends (h : FaceWeights T D lab J p φ) :
    QuotientWeights T D lab J p h.descend :=
  h.toAbstract.descends.toWeights

end FaceWeights

theorem task_A3_weights (h : FaceWeights T D lab J p φ) :
    ∃! ψ, QuotientWeights T D lab J p ψ ∧ ∀ x, ψ (T.boundary.project p x) = φ x := by
  refine ⟨h.descend, ⟨h.descends, h.descend_project⟩, ?_⟩
  exact fun _ h' => quotient_ext (T:=T) (p:=p) h'.2

theorem quotientWeights_iff :
    QuotientWeights T D lab J p ψ ↔ FaceWeights T D lab J p (ψ ∘ T.boundary.project p) := by
  refine ⟨QuotientWeights.pullback, fun h => ?_⟩
  have e : h.descend = ψ := quotient_ext (T:=T) (p:=p) h.descend_project
  exact e ▸ h.descends

namespace QuotientWeights

def lift (h : QuotientWeights T D lab J p ψ) : T.boundary.Space p → MassVector D :=
  fun z => ⟨ψ z, h.nonneg z, h.total z⟩

theorem toCoordinates (h : QuotientWeights T D lab J p ψ) :
    QuotientCoordinates T D lab J p h.lift :=
  quotientCoordinates_iff.mpr h.pullback.toAbstract

theorem bound (h : QuotientWeights T D lab J p ψ) (x y : T.boundary.Space p) :
    cutNorm D.table (ψ x - ψ y) ≤ diskK * dist x y :=
  h.toCoordinates.lip x y

theorem continuous (h : QuotientWeights T D lab J p ψ) : Continuous ψ :=
  (MassVector.continuous_weights D).comp h.toCoordinates.continuous

theorem continuous_weight (h : QuotientWeights T D lab J p ψ) (k : Fin q) :
    Continuous (fun z => ψ z k) := (continuous_apply k).comp h.continuous

end QuotientWeights

/-- With the input itself as the placement, these are the original constraints. -/
theorem coordinateMap_iff_quotientWeights {X : Model n} {g : X.Space → Weights q} :
    CoordinateMap X D lab g ↔
      QuotientWeights X.pattern D lab (inputSides X D lab) X.p g := by
  constructor
  · intro h
    exact ⟨h.nonneg, h.total, h.corner, fun i j s m => h.side i j s m.2, h.cuts⟩
  intro h
  exact ⟨h.nonneg, h.total, h.mark, fun i j s e => h.trace i j s ⟨s,e⟩, h.cuts⟩

end UltrametricPotentials.Moments.Flip
