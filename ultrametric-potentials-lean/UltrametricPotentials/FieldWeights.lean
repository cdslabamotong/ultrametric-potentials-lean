import ClosedFields

/-!
# Draft 7, Section 6.1. The same constraints in scalar coordinates

The limit can initially be an arbitrary real array. This formulation
derives nonnegativity and normalization in the limit and checks the same
coordinate field simultaneously for every signed cut.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Perturb Vary Collapse Present Reduce Realize Finset Filter Topology

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {J : Set (ℕ × ℕ)}
variable {F : FaceField T D} {φ : Point T.faces → Weights q}

structure FaceWeights (T : Pattern n) (D : LabelMetric q)
    (lab : Fin (n+1) → Fin q) (J : Set (ℕ × ℕ)) (p : Config)
    (φ : Point T.faces → Weights q) : Prop where
  nonneg : ∀ x k, 0 ≤ φ x k
  total : ∀ x, ∑ k, φ x k = 1
  mark : ∀ i (hi : i ≤ n), φ (T.boundary.vertex hi) =
    UltrametricPotentials.vertex (lab (index n i))
  trace : ∀ i j (s : RimSide n i j), (i,j) ∈ J →
    ∀ t (ht : t ∈ Set.Icc (0:ℝ) 1), φ (rimPoint T s ht) =
      lineWeights (lab (index n i)) (lab (index n j)) t
  cuts : ∀ c x y, |cutValue D c (φ x) - cutValue D c (φ y)| ≤
    diskK * diskDist T.faces n p x y

theorem AbstractCoordinates.toWeights (h : AbstractCoordinates T D lab J p F) :
    FaceWeights T D lab J p (fun x => (F x).weights) := by
  refine ⟨fun x => (F x).nonneg, fun x => (F x).total, ?_, ?_, ?_⟩
  · intro i hi
    exact congrArg MassVector.weights (h.mark i hi)
  · intro i j s m t ht
    rw [h.trace i j s m t ht]
    exact funext (MassVector.blend_apply _ _ ht)
  intro c x y
  rw [← Real.dist_eq]
  exact (MassVector.cut_distance_le c (F x) (F y)).trans (h.lip x y)

namespace FaceWeights

def lift (h : FaceWeights T D lab J p φ) : FaceField T D :=
  fun x => ⟨φ x, h.nonneg x, h.total x⟩

theorem toAbstract (h : FaceWeights T D lab J p φ) :
    AbstractCoordinates T D lab J p h.lift := by
  constructor
  · intro x y
    obtain ⟨c, e⟩ := MassVector.attaining_cut (h.lift x) (h.lift y)
    rw [← e, Real.dist_eq]
    exact h.cuts c x y
  · exact fun i hi => MassVector.ext (h.mark i hi)
  intro i j s m t ht
  apply MassVector.ext
  exact (h.trace i j s m t ht).trans (funext (MassVector.blend_apply
    (targets D lab (index n i)) (targets D lab (index n j)) ht)).symm

theorem bound (h : FaceWeights T D lab J p φ) (x y : Point T.faces) :
    cutNorm D.table (φ x - φ y) ≤ diskK * diskDist T.faces n p x y :=
  h.toAbstract.lip x y

end FaceWeights

def weightPairs (T : Pattern n) (D : LabelMetric q) (lab : Fin (n+1) → Fin q)
    (cap : Moments.Table) (J : Set (ℕ × ℕ)) : Set (Config × (Point T.faces → Weights q)) :=
  {z | z.1 ∈ Present.slice T (occurrenceCosts D lab) cap ∧
    FaceWeights T D lab J z.1 z.2}

def readWeights (T : Pattern n) (D : LabelMetric q) (z : FieldPair T D) :
    Config × (Point T.faces → Weights q) := (z.1, fun x => (z.2 x).weights)

theorem continuous_readWeights (T : Pattern n) (D : LabelMetric q) :
    Continuous (readWeights T D) := by
  apply continuous_fst.prodMk
  apply continuous_pi
  exact fun x => (MassVector.continuous_weights D).comp
    ((continuous_apply x).comp continuous_snd)

theorem weightPairs_image (T : Pattern n) (D : LabelMetric q) (lab : Fin (n+1) → Fin q)
    (cap : Moments.Table) (J : Set (ℕ × ℕ)) :
    weightPairs T D lab cap J = readWeights T D '' fieldPairs T D lab cap J := by
  ext z
  constructor
  · intro h
    exact ⟨(z.1, h.2.lift), ⟨h.1, h.2.toAbstract⟩, rfl⟩
  rintro ⟨w, h, rfl⟩
  exact ⟨h.1, h.2.toWeights⟩

theorem weightPairs_compact (T : Pattern n) (D : LabelMetric q) (lab : Fin (n+1) → Fin q)
    (cap : Moments.Table) (J : Set (ℕ × ℕ)) :
    IsCompact (weightPairs T D lab cap J) := by
  rw [weightPairs_image]
  exact (fieldPairs_compact T D lab cap J).image (continuous_readWeights T D)

theorem weightPairs_closed (T : Pattern n) (D : LabelMetric q) (lab : Fin (n+1) → Fin q)
    (cap : Moments.Table) (J : Set (ℕ × ℕ)) :
    IsClosed (weightPairs T D lab cap J) :=
  (weightPairs_compact T D lab cap J).isClosed

end UltrametricPotentials.Moments.Flip
