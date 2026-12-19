import EligibleConnectivity
import IntrinsicPlane
import Mathlib.Analysis.Convex.Segment

/-!
# Empty closed diameter disks

All lengths are computed by the Euclidean distSq of Theorem 1.1. The
ambient type is a pair of reals, whose default metric is a sup metric.
The segment and openSegment below use just the real vector space structure.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials
open Relation Finset
open scoped Classical

variable {n : ℕ} {p : Sites n} {b : Table n} {i j k l : Fin n}

namespace EligibleGraph
variable {A B C D X : Plane} {t : ℝ}

/-- Squared distance from the midpoint minus the squared radius. -/
def power (A B X : Plane) : ℝ :=
  (X.1-A.1)*(X.1-B.1) + (X.2-A.2)*(X.2-B.2)

theorem power_left (A B : Plane) : power A B A = 0 := by simp [power]
theorem power_right (A B : Plane) : power A B B = 0 := by simp [power]

theorem power_dist (A B X : Plane) :
    2 * power A B X = distSq A X + distSq X B - distSq A B := by
  unfold power distSq
  ring

theorem power_center (A B X : Plane) :
    4 * power A B X = 4 * distSq (interpolate A B (1/2)) X - distSq A B := by
  simp only [power,interpolate,distSq]
  ring

theorem distSq_pos (h : A ≠ B) : 0 < distSq A B :=
  lt_of_not_ge (fun e => h (Intrinsic.zero_dist e))

theorem shorter (u : A ≠ X) (v : X ≠ B) (h : power A B X ≤ 0) :
    distSq A X < distSq A B ∧ distSq X B < distSq A B := by
  constructor <;> linarith only [power_dist A B X,distSq_pos u,distSq_pos v,h]

/-- Both endpoints are permitted on the circumference. All other
sites are strictly outside, including in the presence of length ties. -/
def EmptyDiameter (p : Sites n) (i j : Fin n) : Prop :=
  ∀ k, k ≠ i → k ≠ j → 0 < power (p i) (p j) (p k)

theorem empty_diameter (hp : Function.Injective p) (hb : IsBottleneck p b)
    (e : Eligible p b i j) : EmptyDiameter p i j := by
  intro k ki kj
  apply lt_of_not_ge
  intro h
  obtain ⟨u,v⟩ := shorter (hp.ne ki.symm) (hp.ne kj) h
  exact (hb.eligible_iff e.1).mp e (ReflTransGen.tail (b := k) (.single u) v)

theorem EmptyDiameter.outside (h : EmptyDiameter p i j) (ki : k ≠ i) (kj : k ≠ j) :
    distSq (p i) (p j) <
      4 * distSq (interpolate (p i) (p j) (1/2)) (p k) := by
  linarith only [power_center (p i) (p j) (p k),h k ki kj]

theorem EmptyDiameter.nonneg (h : EmptyDiameter p i j) (k : Fin n) :
    0 ≤ power (p i) (p j) (p k) := by
  by_cases a : k = i
  · rw [a,power_left]
  by_cases c : k = j
  · rw [c,power_right]
  exact (h k a c).le

theorem EmptyDiameter.closed_iff (h : EmptyDiameter p i j) (k : Fin n) :
    4 * distSq (interpolate (p i) (p j) (1/2)) (p k) ≤ distSq (p i) (p j) ↔
      k = i ∨ k = j := by
  constructor
  · intro m
    by_cases a : k = i
    · exact .inl a
    exact .inr (by_contra fun c => not_le_of_gt (h.outside a c) m)
  rintro (rfl|rfl)
  · linarith only [power_center (p k) (p j) (p k),power_left (p k) (p j)]
  · linarith only [power_center (p i) (p k) (p k),power_right (p i) (p k)]

theorem mem_segment_iff :
    X ∈ segment ℝ A B ↔ ∃ t ∈ Set.Icc (0:ℝ) 1, interpolate A B t = X := by
  rw [segment_eq_image]
  rfl

theorem mem_open_iff :
    X ∈ openSegment ℝ A B ↔ ∃ t ∈ Set.Ioo (0:ℝ) 1, interpolate A B t = X := by
  rw [openSegment_eq_image]
  rfl

theorem power_on_edge (A B : Plane) (t : ℝ) :
    power A B (interpolate A B t) = -(t*(1-t)*distSq A B) := by
  simp only [power,interpolate,distSq]
  ring

theorem power_nonpos (m : X ∈ segment ℝ A B) : power A B X ≤ 0 := by
  obtain ⟨t,ht,rfl⟩ := mem_segment_iff.mp m
  rw [power_on_edge]
  exact neg_nonpos.mpr (mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (distSq_nonneg _ _))

theorem EmptyDiameter.site_iff (h : EmptyDiameter p i j) (k : Fin n) :
    p k ∈ segment ℝ (p i) (p j) ↔ k = i ∨ k = j := by
  constructor
  · intro m
    by_cases ki : k = i
    · exact .inl ki
    exact .inr (by_contra fun kj => not_le_of_gt (h k ki kj) (power_nonpos m))
  rintro (rfl|rfl)
  · exact left_mem_segment _ _ _
  · exact right_mem_segment _ _ _

theorem EmptyDiameter.no_site (h : EmptyDiameter p i j)
    (hp : Function.Injective p) (ij : i ≠ j) (k : Fin n) :
    p k ∉ openSegment ℝ (p i) (p j) := by
  intro m
  obtain ⟨t,ht,e⟩ := mem_open_iff.mp m
  have a := h.nonneg k
  rw [← e,power_on_edge] at a
  exact (not_lt_of_ge a) (neg_neg_of_pos
    (mul_pos (mul_pos ht.1 (sub_pos.mpr ht.2)) (distSq_pos (hp.ne ij))))

end EligibleGraph
end UltrametricPotentials
