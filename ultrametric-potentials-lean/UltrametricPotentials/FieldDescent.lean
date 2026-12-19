import InputTraces

/-!
# Draft 7, Section 6.1. Descent through the intrinsic metric quotient

The input specifies J once. No face needs positive area. The map is
unique relative to the given field on the abstract faces.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Perturb Vary Collapse Present Reduce Realize Finset Filter Topology

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {J : Set (ℕ × ℕ)}

structure QuotientCoordinates (T : Pattern n) (D : LabelMetric q)
    (lab : Fin (n+1) → Fin q) (J : Set (ℕ × ℕ)) (p : Config)
    (G : T.boundary.Space p → MassVector D) : Prop where
  lip : ∀ x y, dist (G x) (G y) ≤ diskK * dist x y
  mark : ∀ i, i ≤ n → G (projection T.boundary p (corner i)) = targets D lab (index n i)
  trace : ∀ i j, RimSide n i j → (i,j) ∈ J →
    ∀ t ∈ Set.Icc (0:ℝ) 1, G (projection T.boundary p (edgePoint i j t)) =
      MassVector.blend (targets D lab (index n i)) (targets D lab (index n j)) t

variable {F : FaceField T D} {G : T.boundary.Space p → MassVector D}

namespace AbstractCoordinates

/-- Use equality of the entire probability vector on each zero class. -/
def descend (h : AbstractCoordinates T D lab J p F) : T.boundary.Space p → MassVector D :=
  Quotient.lift (s := T.boundary.zero p) F (fun _ _ e => h.eq_of_zero e)

theorem descend_project (h : AbstractCoordinates T D lab J p F) (x : Point T.faces) :
    h.descend (T.boundary.project p x) = F x := rfl

theorem descends (h : AbstractCoordinates T D lab J p F) :
    QuotientCoordinates T D lab J p h.descend := by
  constructor
  · intro x y
    obtain ⟨a,rfl⟩ := T.boundary.projection_onto p x
    obtain ⟨b,rfl⟩ := T.boundary.projection_onto p y
    rw [h.descend_project, h.descend_project, T.boundary.projection_dist]
    exact h.lip a b
  · intro i hi
    rw [projected _ _ (T.boundary.corner_in hi)]
    exact h.mark i hi
  intro i j s m t ht
  rw [projected _ _ (rim_in_domain T s ht)]
  exact h.trace i j s m t ht

end AbstractCoordinates

namespace QuotientCoordinates

theorem pullback (h : QuotientCoordinates T D lab J p G) :
    AbstractCoordinates T D lab J p (G ∘ T.boundary.project p) := by
  constructor
  · exact fun a b => h.lip (T.boundary.project p a) (T.boundary.project p b)
  · intro i hi
    have e := h.mark i hi
    rw [projected _ _ (T.boundary.corner_in hi)] at e
    exact e
  intro i j s m t ht
  have e := h.trace i j s m t ht
  rw [projected _ _ (rim_in_domain T s ht)] at e
  exact e

theorem lipschitz (h : QuotientCoordinates T D lab J p G) :
    LipschitzWith ⟨diskK, diskK_pos.le⟩ G :=
  LipschitzWith.of_dist_le_mul h.lip

theorem continuous (h : QuotientCoordinates T D lab J p G) : Continuous G :=
  h.lipschitz.continuous

end QuotientCoordinates

/-- Uniqueness of any function with the specified pullback. -/
theorem quotient_ext {Y : Type*} {g g' : T.boundary.Space p → Y}
    (h : ∀ x, g (T.boundary.project p x) = g' (T.boundary.project p x)) :
    g = g' := by
  funext z
  obtain ⟨x,rfl⟩ := T.boundary.projection_onto p z
  exact h x

theorem task_A3 (h : AbstractCoordinates T D lab J p F) :
    ∃! G, QuotientCoordinates T D lab J p G ∧ ∀ x, G (T.boundary.project p x) = F x := by
  refine ⟨h.descend, ⟨h.descends, h.descend_project⟩, ?_⟩
  exact fun _ h' => quotient_ext (T:=T) (p:=p) h'.2

theorem quotientCoordinates_iff :
    QuotientCoordinates T D lab J p G ↔
      AbstractCoordinates T D lab J p (G ∘ T.boundary.project p) := by
  refine ⟨QuotientCoordinates.pullback, fun h => ?_⟩
  have e : h.descend = G := quotient_ext (T:=T) (p:=p) h.descend_project
  exact e ▸ h.descends

end UltrametricPotentials.Moments.Flip
