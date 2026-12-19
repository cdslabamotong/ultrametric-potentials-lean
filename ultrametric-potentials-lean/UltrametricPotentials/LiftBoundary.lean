import LiftIncidence
import FlatDiameter

/-! Boundary gaps, including supporting lines with more than two sites. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Delaunay
open Moments EligibleGraph Finset
open scoped Classical

variable {n : ℕ} {p : Sites n} {h w : Fin n → ℝ} {i j k l : Fin n}
  {f g : Plane → ℝ} {X : Plane} {S T : Set (Fin n)}

/-- Consecutive sites on a supporting line, oriented with the hull on the left. -/
def BoundaryGap (p : Sites n) (i j : Fin n) : Prop :=
  i ≠ j ∧ (∀ k, 0 ≤ area (p i) (p j) (p k)) ∧
    ∀ k, p k ∉ openSegment ℝ (p i) (p j)

theorem line_power (hp : Function.Injective p) (ne : i ≠ j)
    (gap : ∀ a, p a ∉ openSegment ℝ (p i) (p j))
    (d : area (p i) (p j) (p k) = 0) (ki : k ≠ i) (kj : k ≠ j) :
    0 < power (p i) (p j) (p k) := by
  obtain ⟨t,e⟩ := Reduce.line_param (hp.ne ne) d
  have eq : p k = interpolate (p i) (p j) t := e
  have z : t ≠ 0 := fun h => hp.ne ki (eq.trans (by simp [h,interpolate]))
  have o : t ≠ 1 := fun h => hp.ne kj (eq.trans (by simp [h,interpolate]))
  have neg : t * (1-t) < 0 := by
    rcases lt_or_gt_of_ne z with a|a
    · exact mul_neg_of_neg_of_pos a (by linarith)
    rcases lt_or_gt_of_ne o with b|b
    · exact (gap k (mem_open_iff.mpr ⟨t,⟨a,b⟩,eq.symm⟩)).elim
    exact mul_neg_of_pos_of_neg a (by linarith)
  rw [eq,power_on_edge]
  exact neg_pos.mpr (mul_neg_of_neg_of_pos neg (distSq_pos (hp.ne ne)))

/-- On the supporting line alone, the empty-diameter comparison is
valid for consecutive sites even when the full disk contains other sites. -/
theorem line_endpoint (hp : Function.Injective p) (ne : i ≠ j)
    (gap : ∀ a, p a ∉ openSegment ℝ (p i) (p j))
    (line : ∀ a ∈ S, area (p i) (p j) (p a) = 0)
    (circle : OnEmptyCircle p S) (m : X ∈ openSegment ℝ (p i) (p j))
    (v : X ∈ cell p S) : i ∈ S := by
  obtain ⟨O,r,out,on⟩ := circle
  by_contra no
  let F := separator (p i) (p j) O r
  have sub : p '' S ⊆ {x | 0 ≤ F x ∧ (F x = 0 → x = p j)} := by
    rintro _ ⟨a,ha,rfl⟩
    simp only [Set.mem_setOf_eq,F,separator,on a ha,sub_self,sub_zero]
    by_cases e : a = j
    · simp [e,power_right]
    have pos := line_power hp ne gap (line a ha) (fun h => no (h ▸ ha)) e
    exact ⟨pos.le,fun h => (pos.ne' h).elim⟩
  obtain ⟨nn,eq⟩ := convexHull_min sub (separator_convex _ _ _ _ _) v
  have le : F X ≤ 0 := separator_nonpos (out i) (out j) (openSegment_subset_segment _ _ _ m)
  exact gap j (eq (le_antisymm le nn) ▸ m)

theorem BoundaryGap.endpoints (h : BoundaryGap p i j) (hp : Function.Injective p)
    (circle : OnEmptyCircle p S) (m : X ∈ openSegment ℝ (p i) (p j))
    (v : X ∈ cell p S) : i ∈ S ∧ j ∈ S := by
  let U := {a ∈ S | area (p i) (p j) (p a) = 0}
  have z : area (p i) (p j) X = 0 := by
    obtain ⟨t,_,rfl⟩ := mem_open_iff.mp m
    exact Moments.collinear _ _ t
  have c : 0 ≤ area (p i) (p j) X ∧ (0 = area (p i) (p j) X → X ∈ cell p U) := by
    refine (flat_const 0).compare (flat_area _ _) (convex_convexHull ℝ _) ?_ v
    rintro _ ⟨a,ma,rfl⟩
    exact ⟨h.2.1 a,fun e => in_cell p (show a ∈ U from ⟨ma,e.symm⟩)⟩
  have mU := c.2 z.symm
  have d : OnEmptyCircle p U := by
    obtain ⟨O,r,out,on⟩ := circle
    exact ⟨O,r,out,fun a ma => on a ma.1⟩
  have l := line_endpoint hp h.1 h.2.2 (fun a (ma : a ∈ U) => ma.2) d m mU
  have rev (a) (ma : a ∈ U) : area (p j) (p i) (p a) = 0 := by
    rw [Moments.flip,ma.2,neg_zero]
  have r := line_endpoint hp h.1.symm (by rw [openSegment_symm]; exact h.2.2) rev d
    (by rw [openSegment_symm]; exact m) mU
  exact ⟨l.1,r.1⟩

end UltrametricPotentials.Delaunay
