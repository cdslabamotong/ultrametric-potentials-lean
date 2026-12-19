import LimitDescent
import CompactLimits

/-!
# Draft 7, Section 6.1. Compactness as a consequence of descent

Goodness means existence of a coordinate map on the actual quotient.
For each pattern, descent identifies these placements with a projection
of the compact set from A2. A finite union and a continuous image give
compactness of the set of squared-distance vectors.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Perturb Vary Collapse Present Reduce Realize Finset Filter Topology

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {J : Set (ℕ × ℕ)}

variable {cap : Moments.Table} {X : Model n} {z : Presentation n}

/-- Use the original label metric, corner occurrences and directed traces. -/
def Good (D : LabelMetric q) (lab : Fin (n+1) → Fin q) (J : Set (ℕ × ℕ))
    (z : Presentation n) : Prop :=
  ∃ ψ, QuotientWeights z.1 D lab J z.2 ψ

theorem good_iff_field :
    Good D lab J z ↔ ∃ F, AbstractCoordinates z.1 D lab J z.2 F := by
  constructor
  · rintro ⟨ψ,h⟩
    exact ⟨_, h.pullback.toAbstract⟩
  rintro ⟨F,h⟩
  exact ⟨_, h.descends.toWeights⟩

theorem good_iff_weights :
    Good D lab J z ↔ ∃ φ, FaceWeights z.1 D lab J z.2 φ := by
  constructor
  · rintro ⟨ψ,h⟩
    exact ⟨_, h.pullback⟩
  rintro ⟨φ,h⟩
  exact ⟨_, h.descends⟩

theorem good_of_solution
    (ok : Admissible T (occurrenceCosts D lab) (inputCaps X) p)
    (h : Solution T p (targets D lab) (costs D lab) diskK (MassVector.affine D)) :
    Good D lab (inputSides X D lab) (T,p) :=
  good_iff_field.mpr (solution_to_field ok h)

/-- Goodness on the input disk itself is the original coordinate problem. -/
theorem good_input_iff :
    Good D lab (inputSides X D lab) (X.pattern, X.p) ↔ ∃ ψ, CoordinateMap X D lab ψ :=
  exists_congr (fun _ => coordinateMap_iff_quotientWeights.symm)

def goodPlacements (T : Pattern n) (D : LabelMetric q) (lab : Fin (n+1) → Fin q)
    (cap : Moments.Table) (J : Set (ℕ × ℕ)) : Set Config :=
  {p | p ∈ Present.slice T (occurrenceCosts D lab) cap ∧ Good D lab J (T,p)}

theorem goodPlacements_image (T : Pattern n) (D : LabelMetric q) (lab : Fin (n+1) → Fin q)
    (cap : Moments.Table) (J : Set (ℕ × ℕ)) :
    goodPlacements T D lab cap J = Prod.fst '' fieldPairs T D lab cap J := by
  ext p
  constructor
  · rintro ⟨hp,hg⟩
    obtain ⟨F,hF⟩ := good_iff_field.mp hg
    exact ⟨(p,F), ⟨hp,hF⟩, rfl⟩
  rintro ⟨⟨p,F⟩,h,rfl⟩
  exact ⟨h.1, good_iff_field.mpr ⟨F,h.2⟩⟩

theorem goodPlacements_compact (T : Pattern n) (D : LabelMetric q)
    (lab : Fin (n+1) → Fin q) (cap : Moments.Table) (J : Set (ℕ × ℕ)) :
    IsCompact (goodPlacements T D lab cap J) := by
  rw [goodPlacements_image]
  exact (fieldPairs_compact T D lab cap J).image continuous_fst

/-- The family allows all normalized orientations with nonnegative face areas. -/
def goodFamily (D : LabelMetric q) (lab : Fin (n+1) → Fin q)
    (cap : Moments.Table) (J : Set (ℕ × ℕ)) : Set (Presentation n) :=
  {z | z ∈ family n (occurrenceCosts D lab) cap ∧ Good D lab J z}

theorem goodFamily_eq (D : LabelMetric q) (lab : Fin (n+1) → Fin q)
    (cap : Moments.Table) (J : Set (ℕ × ℕ)) :
    goodFamily D lab cap J =
      ⋃ T : Pattern n, (fun p => (T,p)) '' goodPlacements T D lab cap J := by
  ext z
  constructor
  · intro h
    exact Set.mem_iUnion.mpr ⟨z.1,z.2,h,rfl⟩
  intro h
  obtain ⟨T,p,hp,rfl⟩ := Set.mem_iUnion.mp h
  exact hp

theorem goodFamily_compact (D : LabelMetric q) (lab : Fin (n+1) → Fin q)
    (cap : Moments.Table) (J : Set (ℕ × ℕ)) :
    IsCompact (goodFamily D lab cap J) := by
  rw [goodFamily_eq]
  exact isCompact_iUnion fun T =>
    (goodPlacements_compact T D lab cap J).image (continuous_const.prodMk continuous_id)

/-- The vector set B in Section 6.1. Both caps and J come from X. -/
def goodSquares (X : Model n) (D : LabelMetric q) (lab : Fin (n+1) → Fin q) :=
  squares '' goodFamily D lab (inputCaps X) (inputSides X D lab)

theorem task_A4 (X : Model n) (D : LabelMetric q) (lab : Fin (n+1) → Fin q) :
    IsCompact (goodSquares X D lab) :=
  (goodFamily_compact D lab (inputCaps X) (inputSides X D lab)).image (squares_continuous n)

end UltrametricPotentials.Moments.Flip
