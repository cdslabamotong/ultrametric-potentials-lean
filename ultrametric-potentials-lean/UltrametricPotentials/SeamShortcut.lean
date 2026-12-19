import SubdiskWalk
/-! A detour through a second piece cannot shorten distances if the shared set retains its metric. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j k l m r a b : ℕ} {M : Model n} {H : Pattern n} {p : Config}
  {A B C : Arm (Fin (n+1))} {L R : Faces} {I J : Finset ℕ}

section
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {e : X → Y}
    {F : Finset (Set Y)} {O : Set Y} {x : X} {z : Y} {c : ℝ}

/-- Parent faces are either images of isometric pieces or outside.
Points of X whose images also lie outside have their mutual distances preserved. -/
structure CutMetric (F : Finset (Set Y)) (e : X → Y) (O : Set Y) : Prop where
  injective : Function.Injective e
  faces : ∀ W ∈ F, (∃ U : Set X, W = e '' U ∧
    ∀ u ∈ U, ∀ v ∈ U, dist (e u) (e v) = dist u v) ∨ W ⊆ O
  seam : ∀ u, e u ∈ O → ∀ v, e v ∈ O → dist (e u) (e v) = dist u v

/-- At an outside endpoint retain the cost of returning to *each* seam
point via the ambient distance. This invariant allows arbitrary reentry. -/
def ReturnBound (e : X → Y) (O : Set Y) (x : X) (z : Y) (c : ℝ) : Prop :=
  (∀ u, e u = z → dist x u ≤ c) ∧
  (z ∈ O → ∀ v, e v ∈ O → dist x v ≤ c + dist z (e v))

namespace CutMetric
variable (h : CutMetric F e O)
include h

theorem reached (u : X) (v : dist x u ≤ c) : ReturnBound e O x (e u) c := by
  refine ⟨fun y eq => (h.injective eq).symm ▸ v,?_⟩
  intro hu y hy
  rw [h.seam u hu y hy]
  exact (dist_triangle x u y).trans (add_le_add_right v _)

/- Once outside, use the triangle inequality to update every return cost. -/
omit h in
theorem outside {w : Y} (b : ReturnBound e O x z c) (hz : z ∈ O) (hw : w ∈ O) :
    ReturnBound e O x w (c + dist z w) := by
  refine ⟨?_,?_⟩
  · rintro u rfl
    exact b.2 hz u hw
  intro _ v hv
  exact (b.2 hz v hv).trans (by
    rw [add_assoc]
    exact add_le_add_left (dist_triangle z w (e v)) _)

theorem walk (q : BrokenLine F (e x) z c) : ReturnBound e O x z c := by
  induction q with
  | start => exact h.reached _ (le_of_eq (dist_self _))
  | @step p q l W _ f hp hq ih =>
    rcases h.faces W f with ⟨U,rfl,inside⟩|out
    · obtain ⟨u,hu,rfl⟩ := hp
      obtain ⟨v,hv,rfl⟩ := hq
      apply h.reached
      rw [inside u hu v hv]
      exact (dist_triangle x u v).trans (add_le_add_right (ih.1 u rfl) _)
    exact outside ih (out hp) (out hq)

theorem no_shortcut (metric : LengthMetric F) (u v : X) :
    dist u v ≤ dist (e u) (e v) :=
  bound_by_walks metric _ _ fun _ q => (h.walk q).1 v rfl

end CutMetric
end

end UltrametricPotentials.Moments.Flip
