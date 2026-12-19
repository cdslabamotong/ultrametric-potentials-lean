import AbstractFaces

/-!
# The zero-distance quotient of a developed complex

The two quotients can differ. A comparison always takes the images of
the same two abstract points under their respective projections.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Collapse
open Finset Perturb Vary Filter Topology
open scoped Classical
variable {X : Type*} {F : Finset (Set X)} {D E : X → Plane} {a b c : X}
  {k n i j : ℕ} {s t ε : ℝ} {p q : Config}
variable {K : Faces}

namespace Boundary
variable (H : Boundary K n) (p : Config)

include H in
theorem nonneg (x y : Point K) : 0 ≤ diskDist K n p x y :=
  travel_nonneg (H.join x.property y.property) _

theorem self (n : ℕ) (x : Point K) : diskDist K n p x x = 0 :=
  travel_self _ _ _

theorem symm (n : ℕ) (x y : Point K) : diskDist K n p x y = diskDist K n p y x :=
  travel_symm _ _ _ _

include H in
theorem triangle (x y z : Point K) :
    diskDist K n p x z ≤ diskDist K n p x y + diskDist K n p y z :=
  travel_triangle (H.join x.property y.property) (H.join y.property z.property) _

def zero : Setoid (Point K) where
  r x y := diskDist K n p x y = 0
  iseqv := by
    refine ⟨self p n,?_,?_⟩
    · intro x y h
      exact (symm p n y x).trans h
    intro x y z h g
    exact le_antisymm ((H.triangle p x y z).trans (by rw [h,g,add_zero])) (H.nonneg p x z)

include H in
theorem invariant (x y u v : Point K)
    (l : diskDist K n p x u = 0) (r : diskDist K n p y v = 0) :
    diskDist K n p x y = diskDist K n p u v := by
  have l' := (symm p n u x).trans l
  have r' := (symm p n v y).trans r
  apply le_antisymm
  · linarith only [H.triangle p x u y,H.triangle p u v y,l,r']
  · linarith only [H.triangle p u x v,H.triangle p x y v,l',r]

/-- Identify exactly those points at zero walk distance. -/
def Space := Quotient (H.zero p)

def project (x : Point K) : H.Space p := Quotient.mk (H.zero p) x

def metricDist : H.Space p → H.Space p → ℝ :=
  Quotient.lift₂ (diskDist K n p) (H.invariant p)

instance metric : MetricSpace (H.Space p) where
  dist := H.metricDist p
  dist_self := fun x => Quotient.inductionOn x (self p n)
  dist_comm := fun x y => Quotient.inductionOn₂ x y (symm p n)
  dist_triangle := fun x y z => Quotient.inductionOn₃ x y z (H.triangle p)
  eq_of_dist_eq_zero := by
    intro x y
    induction x, y using Quotient.inductionOn₂ with
    | _ a b => exact fun h => Quotient.sound h

theorem projection_dist (x y : Point K) :
    dist (H.project p x) (H.project p y) = diskDist K n p x y := rfl

theorem projection_eq (x y : Point K) :
    H.project p x = H.project p y ↔ diskDist K n p x y = 0 := by
  rw [← H.projection_dist p,dist_eq_zero]

theorem projection_onto : Function.Surjective (H.project p) := by
  intro y
  exact Quotient.inductionOn y fun x => ⟨x,rfl⟩

theorem face_distance {A : Finset ℕ} (ha : A ∈ K) (x y : Point K)
    (hx : x.val ∈ simplex A) (hy : y.val ∈ simplex A) :
    dist (H.project p x) (H.project p y) = length (position p n x.val) (position p n y.val) :=
  same_face n p x y ha hx hy

/-- The statement compares two genuine metric spaces, even at a collapse. -/
theorem quotient_bound (q : Config) (x y : Point K) :
    |dist (H.project p x) (H.project p y) - dist (H.project q x) (H.project q y)|
      ≤ 2*(K.card:ℝ)*maxMove n p q :=
  section_5_1_bound H p q x y

end Boundary

end UltrametricPotentials.Moments.Collapse
