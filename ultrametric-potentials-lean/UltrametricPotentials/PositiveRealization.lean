import OrientedSeams
/-! Realize every strictly oriented presentation in its own metric quotient.
In particular, the realization is compact and has the CAT comparison
and flat charts used in the intrinsic extension argument. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Realize
open Intrinsic Perturb Vary Collapse Present Reduce Finset
open scoped Classical
variable {n i j k l m r a b c d : ℕ} {K H : Faces} {A B I J : Finset ℕ}
    {x y : Node} {p : Config} {T : Pattern n} {t : ℝ}

namespace Model
variable (M : Model n)
variable {u v z : M.Space} {U V : Set M.Space}

def cat : CAT M.Space :=
  (M.polygon.mesh.tree.piece M.polygon.cell).toCAT

theorem charts : FlatCharts M.dev M.marks := M.polygon.mesh.charts

theorem metric_table : SameTable n (corners M.mark) (cornerDist M.pattern.faces n M.p) :=
  fun _ hi _ hj => M.dist_mark hi hj

theorem affine_table {q : Config} {E : M.Space → Plane}
    (placed : Placement M.dev M.mark n M.faces q E) :
    SameTable n (Vary.distances M.faces M.mark E) (cornerDist M.pattern.faces n q) :=
  M.matching.metric M.indexed placed

theorem extension {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (G : CAT Y) {P : Finset M.Space} (sub : M.marks ⊆ P) (g : P → Y)
    (lip : ∀ i j : P, dist (g i) (g j) ≤ dist i.val j.val) :
    ∃ f : M.Space → Y, (∀ i : P, f i.val = g i) ∧ ∀ a b, dist (f a) (f b) ≤ dist a b :=
  polygon_extension M.polygon G sub g lip

end Model

/-- The requested indexed realization. The metric space is fixed in the
conclusion and is exactly the one used for the compactness argument. -/
theorem positive_realization (T : Pattern n) (p : Config) (pos : StrictFaces T.faces p) :
    ∃ (D : T.boundary.Space p → Plane) (C : Finset (T.boundary.Space p))
      (F : Finset (Set (T.boundary.Space p))) (v : ℕ → T.boundary.Space p)
      (R : Triangulation (D ∘ v) n),
      Indexed D C F v R ∧ Matches D v F T ∧ (∀ i ≤ n, D (v i) = p i) ∧
      SameTable n (corners v) (cornerDist T.faces n p) ∧
      IsCompact (Set.univ : Set (T.boundary.Space p)) ∧ Nonempty (CAT (T.boundary.Space p)) := by
  let M := Model.mk T p pos
  exact ⟨M.dev,M.marks,M.faces,M.mark,M.triangulation,M.indexed,M.matching,
    fun _ hi => M.dev_mark hi,M.metric_table,M.compact,⟨M.cat⟩⟩

/-- The quotient projection in the strictly positive case is bijective.
In particular the inverse can be used to read barycentric coordinates. -/
theorem material_bijection (pos : StrictFaces T.faces p) :
    Function.Bijective (T.boundary.project p) :=
  ⟨projection_injective pos,T.boundary.projection_onto p⟩

end UltrametricPotentials.Moments.Realize
