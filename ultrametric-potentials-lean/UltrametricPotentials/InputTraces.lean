import FieldLimits

/-!
# Draft 7, Section 6.1. Sides prescribed by the input disk

The directed side n to 0 uses the cap stored at (0,n). Every input-tight
side remains tight even if the candidate has zero-area faces. The trace
set does not acquire sides that become tight only in the candidate.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Perturb Vary Collapse Present Reduce Realize Finset Filter Topology

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {J : Set (ℕ × ℕ)}
variable {X : Model n}

/-- The upper bounds in the manuscript are the input distances. -/
def inputCaps (X : Model n) : Moments.Table := cornerDist X.pattern.faces n X.p

theorem inputSides_tight
    (ok : Admissible T (occurrenceCosts D lab) (inputCaps X) p)
    (m : (i,j) ∈ inputSides X D lab) :
    cornerDist T.faces n p i j = occurrenceCosts D lab i j := by
  obtain ⟨s, tight⟩ : RimSide n i j ∧ inputCaps X i j = occurrenceCosts D lab i j := m
  rcases s with ⟨rfl, hi⟩ | ⟨last, first⟩
  · obtain ⟨lo, up⟩ := ok.2 _ _ (Nat.lt_succ_self i) hi
    exact le_antisymm ((up (.inl rfl)).trans_eq tight) lo
  subst i
  subst j
  have pos := T.boundary.size
  have e : cornerDist T.faces n p n 0 = cornerDist T.faces n p 0 n :=
    travel_symm _ _ _ _
  have rev : inputCaps X 0 n = inputCaps X n 0 := mark_symm X (Nat.zero_le _) le_rfl
  have sym := (occurrence_ultra D lab).1 0 (Nat.zero_le _) n le_rfl
  obtain ⟨lo, up⟩ := ok.2 0 n pos le_rfl
  exact e.trans (le_antisymm ((up (.inr ⟨rfl,rfl⟩)).trans_eq (rev.trans tight))
    (sym.symm.trans_le lo))

/-- A solution having traces on all candidate-tight sides gives a field
with the smaller, fixed trace set. The solution can be on a quotient
with collapsed faces. -/
theorem solution_to_field
    (ok : Admissible T (occurrenceCosts D lab) (inputCaps X) p)
    (h : Solution T p (targets D lab) (costs D lab) diskK (MassVector.affine D)) :
    ∃ F, AbstractCoordinates T D lab (inputSides X D lab) p F := by
  obtain ⟨G, lip, mark, trace⟩ := h
  refine ⟨G ∘ T.boundary.project p, ?_, ?_, ?_⟩
  · exact fun x y => lip (T.boundary.project p x) (T.boundary.project p y)
  · intro i hi
    have a := mark i hi
    rw [projected _ _ (T.boundary.corner_in hi)] at a
    exact a
  intro i j s m t ht
  have a := trace i j s (inputSides_tight ok m) t ht
  rw [projected _ _ (rim_in_domain T s ht)] at a
  exact a

/-- This uses exactly the conclusion of the selected-minimum argument
in Section 5.2 and keeps the same map on all abstract points. -/
theorem CoordinateMap.fixed_traces {M : Model n} {φ : M.Space → Weights q}
    (h : CoordinateMap M D lab φ)
    (ok : Admissible M.pattern (occurrenceCosts D lab) (inputCaps X) M.p) :
    FaceWeights M.pattern D lab (inputSides X D lab) M.p
      (φ ∘ M.pattern.boundary.project M.p) := by
  have hf := h.realizes
  have ha : AbstractCoordinates M.pattern D lab (inputSides X D lab) M.p
      (h.lift ∘ M.pattern.boundary.project M.p) := by
    constructor
    · exact fun x y => hf.lip (M.pattern.boundary.project M.p x) (M.pattern.boundary.project M.p y)
    · intro i hi
      have a := hf.mark i hi
      rw [Model.mark, Model.put, projected _ _ (M.pattern.boundary.corner_in hi)] at a
      exact a
    intro i j s m t ht
    have a := hf.side i j s (inputSides_tight ok m) t ht
    rw [Model.put, projected _ _ (rim_in_domain M.pattern s ht)] at a
    exact a
  exact ha.toWeights

theorem inputPairs_compact (X : Model n) (T : Pattern n) (D : LabelMetric q)
    (lab : Fin (n+1) → Fin q) :
    IsCompact (fieldPairs T D lab (inputCaps X) (inputSides X D lab)) :=
  fieldPairs_compact _ _ _ _ _

end UltrametricPotentials.Moments.Flip
