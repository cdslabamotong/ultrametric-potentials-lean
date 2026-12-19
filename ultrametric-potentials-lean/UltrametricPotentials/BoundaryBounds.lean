import RootNormalization

/-!
# Boundary caps control every developed position
All lengths in the hypothesis are intrinsic. Each actual polygon side
is in a closed face, so its length is exactly the Euclidean step used below.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Present
open Finset Collapse Vary Perturb Topology Filter
open scoped Classical
variable {n l i j k r : ℕ} {K L : Faces} {p q : Config} {b cap w : Moments.Table}

variable {T : Pattern n}

theorem side_in_face (T : Pattern n) (lt : i < j) (le : j ≤ n) (side : IsSide n i j) :
    ∃ A ∈ T.faces, i ∈ A ∧ j ∈ A := by
  rcases side with rfl|⟨rfl,rfl⟩
  · exact T.boundary.successive i le
  exact T.split.base T.size

theorem side_distance (T : Pattern n) (p : Config) (lt : i < j) (le : j ≤ n)
    (side : IsSide n i j) : cornerDist T.faces n p i j = length (p i) (p j) := by
  obtain ⟨A,m,x,y⟩ := side_in_face T lt le side
  unfold cornerDist Vary.distances
  rw [sameCell (F:=cells T.faces) _ (mem_image_of_mem simplex m) (corner_mem.mpr x) (corner_mem.mpr y),
      position_corner p (lt.le.trans le),position_corner p le]

theorem edge_bound (h : Within n b cap (cornerDist T.faces n p)) (hi : i < n) :
    length (p i) (p (i+1)) ≤ cap i (i+1) := by
  have z : IsSide n i (i+1) := .inl rfl
  rw [← side_distance T p (Nat.lt_succ_self i) hi z]
  exact (h _ _ (Nat.lt_succ_self i) hi).2 z

theorem chain_bound (h : Within n b cap (cornerDist T.faces n p)) (hi : i ≤ n) :
    length (p 0) (p i) ≤ ∑ j ∈ range i, cap j (j+1) := by
  induction i with
  | zero => simp [length,distSq]
  | succ i ih =>
    rw [sum_range_succ]
    exact (triangle_length _ (p i) _).trans (add_le_add (ih (by omega)) (edge_bound h hi))

def radius (n : ℕ) (cap : Moments.Table) : ℝ :=
  ∑ i ∈ range n, |cap i (i+1)|

theorem radius_nonneg (n : ℕ) (cap : Moments.Table) : 0 ≤ radius n cap :=
  sum_nonneg (fun _ _ => abs_nonneg _)

theorem rooted_bound (h : Within n b cap (cornerDist T.faces n p))
    (root : p 0 = 0) (hi : i ≤ n) : length 0 (p i) ≤ radius n cap := by
  have chain := chain_bound h hi
  rw [root] at chain
  exact chain.trans ((sum_le_sum (fun j _ => le_abs_self (cap j (j+1)))).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono hi) (fun _ _ _ => abs_nonneg _)))

/-- The product metric is used only for compact boxes, never as the disk length. -/
theorem prod_le_length (a c : Plane) : dist a c ≤ length a c := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  apply max_le <;> apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  · change _ ≤ length a c ^ 2
    rw [sq_abs,length_sq,distSq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  change _ ≤ length a c ^ 2
  rw [sq_abs,length_sq,distSq]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem all_bounded (h : Admissible T b cap p) (norm : Normal n p) (i : ℕ) :
    p i ∈ Metric.closedBall (0 : Plane) (radius n cap) := by
  rw [Metric.mem_closedBall,dist_comm]
  by_cases hi : i ≤ n
  · exact (prod_le_length _ _).trans (rooted_bound h.2 norm.1 hi)
  rw [norm.2 _ (lt_of_not_ge hi),dist_self]
  exact radius_nonneg _ _

end UltrametricPotentials.Moments.Present
