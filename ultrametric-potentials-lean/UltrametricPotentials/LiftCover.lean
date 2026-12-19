import LiftTies
import LiftPivot
import LiftHull

/-! A highest lower triangle at X contains X. If X were beyond an
edge, a strict pivot about that edge would improve the value at X. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Delaunay
open Moments EligibleGraph Finset
open scoped Classical

variable {n : ℕ} {p : Sites n} {h w : Fin n → ℝ} {i j k l : Fin n}
  {f g : Plane → ℝ} {X : Plane} {S T : Set (Fin n)}

theorem best_side (u : Generic p w) (m : X ∈ convexHull ℝ (Set.range p))
    (flat : Flat f) (b : Below p w f)
    (best : ∀ a b c, Lower p w a b c → sheet p w a b c X ≤ f X)
    (pos : 0 < area (p i) (p j) (p k))
    (a : f (p i) = w i) (d : f (p j) = w j) (e : f (p k) = w k) :
    0 ≤ area (p i) (p j) X := by
  by_contra! neg
  have up : 0 < area (p j) (p i) X := by rw [Moments.flip]; exact neg_pos.mpr neg
  have slope := flat_area (p j) (p i)
  obtain ⟨t,l,v,ratio,h,eq⟩ := pivot b _ (slope.positive_site m up)
  have other : l ∉ ({i,j,k} : Set (Fin n)) := by
    intro hl
    rcases (show l = i ∨ l = j ∨ l = k from hl) with rfl|rfl|rfl
    · simp only [repeatRight,lt_self_iff_false] at v
    · simp only [repeatLeft,lt_self_iff_false] at v
    rw [Moments.flip] at v
    exact not_lt_of_ge (neg_nonpos.mpr pos.le) v
  have old := flat.interpolate_three pos a d e
  have strict : f (p l) < w l := by
    have hs := u.strict (i := i) (j := j) (k := k) (by rw [old]; exact b) other
    rwa [old] at hs
  have tp : 0 < t := ratio.symm ▸ div_pos (sub_pos.mpr strict) v
  have new := (flat.tilt slope t).interpolate_three (h := w) v
    (by simp [d]) (by simp [a]) eq
  have z := best j i l ⟨v,by rw [new]; exact h⟩
  rw [new] at z
  exact not_le_of_gt (lt_add_of_pos_right (f X) (mul_pos tp up)) z

/-- No genericity of the original sites or exclusion of boundary points. -/
theorem lower_cover (span : Spans p) (u : Generic p w)
    (m : X ∈ convexHull ℝ (Set.range p)) :
    ∃ i j k, Lower p w i j k ∧ X ∈ cell p {i,j,k} := by
  obtain ⟨i,j,k,⟨d,b⟩,best⟩ := best_exists span w X
  refine ⟨i,j,k,⟨d,b⟩,?_⟩
  have a := sheet_on (l := i) d w (by simp)
  have c := sheet_on (l := j) d w (by simp)
  have e := sheet_on (l := k) d w (by simp)
  have d' : 0 < area (p j) (p k) (p i) := by rw [rotate]; exact d
  have d'' : 0 < area (p k) (p i) (p j) := by rw [rotate]; exact d'
  rw [cell_triangle d,Flip.tri_test d]
  exact ⟨best_side u m (flat_sheet _ _ _ _ _) b best d a c e,
    best_side u m (flat_sheet _ _ _ _ _) b best d' c e a,
    best_side u m (flat_sheet _ _ _ _ _) b best d'' e a c⟩

end UltrametricPotentials.Delaunay
