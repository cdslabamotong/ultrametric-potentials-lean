import MeshCharts

/-!
# Draft 2, Lemma 4.1. Intrinsic extension

This formulation starts with a metrically realized finite assembly.
The source comparison and local flatness are conclusions. Neither an
injective development nor convexity of the entire developed image is needed.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Intrinsic

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
  {C A : Finset X} {v : X → Plane} {F : Finset (Set X)}

/-- The finite-domain version of the intrinsic extension lemma. -/
theorem disk_extension (m : Mesh v C F) (G : CAT Y)
    (sub : C ⊆ A) (g : A → Y) (lip : ∀ i j : A, dist (g i) (g j) ≤ dist i.val j.val) :
    ∃ f : X → Y, (∀ i : A, f i.val = g i) ∧ ∀ a b, dist (f a) (f b) ≤ dist a b :=
  flat_extension (m.tree.piece m.cell).toCAT G m.charts sub g lip

/-- The same conclusion for an arbitrary prescribed set containing every corner. -/
theorem disk_extension_set (m : Mesh v C F) (G : CAT Y)
    (S : Set X) (sub : (↑C : Set X) ⊆ S)
    (g : S → Y) (lip : ∀ i j : S, dist (g i) (g j) ≤ dist i.val j.val) :
    ∃ f : X → Y, (∀ i : S, f i.val = g i) ∧ ∀ a b, dist (f a) (f b) ≤ dist a b :=
  flat_extension_set (m.tree.piece m.cell).toCAT G m.charts S sub g lip

end UltrametricPotentials.Intrinsic
