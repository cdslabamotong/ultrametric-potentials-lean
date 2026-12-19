import DescentMoves
import EligibleDiameter
import Mathlib.Analysis.Convex.Topology

/-! A closest point in a nonempty compact convex subset of the plane.
The objective uses Theorem 1.1's explicit Euclidean sum of squares. -/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Hull
open Intrinsic
open scoped Classical

variable {S : Set Plane} {x y z a c : Plane} {R : Plane → Plane}
  {n : ℕ} {p : Sites n} {b : Table n} {φ : Coordinates n}

structure Nearest (S : Set Plane) (x a : Plane) : Prop where
  mem : a ∈ S
  best : ∀ z ∈ S, distSq x a ≤ distSq x z

theorem euclidean_le_iff {u v : Plane} :
    euclidean x y ≤ euclidean u v ↔ distSq x y ≤ distSq u v := by
  rw [← (euclidean_spec x y).2,← (euclidean_spec u v).2,
    sq_le_sq₀ (euclidean_spec x y).1 (euclidean_spec u v).1]

theorem Nearest.minimizes (h : Nearest S x a) (m : z ∈ S) :
    euclidean x a ≤ euclidean x z :=
  euclidean_le_iff.mpr (h.best z m)

theorem nearest_exists (compact : IsCompact S) (ne : S.Nonempty) (x : Plane) :
    ∃ a, Nearest S x a := by
  have ct : Continuous (distSq x) := by unfold distSq; fun_prop
  obtain ⟨a,m,d⟩ := compact.exists_isMinOn ne ct.continuousOn
  exact ⟨a,m,isMinOn_iff.mp d⟩

theorem distance_along (x a z : Plane) (t : ℝ) :
    distSq x (interpolate a z t) =
      distSq x a + t * (-2 * dot (rel a x) (rel a z) + t * distSq a z) := by
  simp only [distSq,interpolate,dot,rel]
  ring

/-- At a minimizer the vector pointing to the source has nonpositive
inner product with every displacement into the set. -/
theorem Nearest.normal (h : Nearest S x a) (cv : Convex ℝ S) (m : z ∈ S) :
    dot (rel a x) (rel a z) ≤ 0 := by
  by_contra! bad
  have neg : -2 * dot (rel a x) (rel a z) < 0 := by linarith only [bad]
  obtain ⟨t,ht,d⟩ := small_pos (tiny_affine neg (distSq a z)) zero_lt_one
  have mem : interpolate a z t ∈ S :=
    cv.segment_subset h.mem m (EligibleGraph.mem_segment_iff.mpr ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩)
  have le := h.best _ mem
  rw [distance_along] at le
  exact (not_lt_of_ge le) (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht.1 d))

theorem inner_identity (x a z : Plane) :
    distSq x z = distSq x a + distSq a z - 2 * dot (rel a x) (rel a z) := by
  simp only [distSq,dot,rel]
  ring

theorem Nearest.pythagorean (h : Nearest S x a) (cv : Convex ℝ S) (m : z ∈ S) :
    distSq x a + distSq a z ≤ distSq x z := by
  rw [inner_identity x a z]
  linarith only [h.normal cv m]

theorem nearest_iff_normal (cv : Convex ℝ S) :
    Nearest S x a ↔ a ∈ S ∧ ∀ z ∈ S, dot (rel a x) (rel a z) ≤ 0 := by
  refine ⟨fun h => ⟨h.mem,fun _ m => h.normal cv m⟩,?_⟩
  rintro ⟨m,d⟩
  refine ⟨m,fun z h => ?_⟩
  rw [inner_identity x a z]
  linarith only [d z h,distSq_nonneg a z]

theorem Nearest.unique (h : Nearest S x a) (cv : Convex ℝ S) (g : Nearest S x c) :
    a = c := by
  apply zero_dist
  linarith only [h.pythagorean cv g.mem,g.best a h.mem]

theorem nearest_unique (compact : IsCompact S) (ne : S.Nonempty) (cv : Convex ℝ S)
    (x : Plane) : ∃! a, Nearest S x a := by
  obtain ⟨a,h⟩ := nearest_exists compact ne x
  exact ⟨a,h,fun _ d => d.unique cv h⟩

end UltrametricPotentials.Hull
