import SeamTraces
/-! A single map on the parent quotient, with its full restrictions and its Lipschitz constant. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j k l m r a b : ℕ} {M : Model n} {H : Pattern n} {p : Config}
  {A B C : Arm (Fin (n+1))} {L R : Faces} {I J : Finset ℕ}
variable {Y : Type*} [MetricSpace Y] {T : Pattern m} {s : Part M a b T A}
    {v : Fin (n+1) → Y} {u : Fin (n+1) → Fin (n+1) → ℝ}
    {K t : ℝ} {J : Interpolation Y}
namespace Division
variable (d : Division M i j) {f : d.left.child.Space → Y} {g : d.right.child.Space → Y}
    {F : M.Space → Y}

theorem cases_point (z : M.Space) :
    (∃ x, d.left.embed x = z) ∨ (∃ y, d.right.embed y = z) := by
  have h : z ∈ Set.range d.left.embed ∪ Set.range d.right.embed := by
    rw [d.regions.2.2.1]
    trivial
  exact h

def Pastes (f : d.left.child.Space → Y) (g : d.right.child.Space → Y)
    (F : M.Space → Y) : Prop :=
  (∀ x, F (d.left.embed x) = f x) ∧ ∀ y, F (d.right.embed y) = g y

omit [MetricSpace Y] in
theorem paste_exists (agree : ∀ x y, d.left.embed x = d.right.embed y → f x = g y) :
    ∃ F, d.Pastes f g F := by
  have single (z : M.Space) : ∃ w : Y,
      (∀ x, d.left.embed x = z → w = f x) ∧
      (∀ y, d.right.embed y = z → w = g y) := by
    rcases d.cases_point z with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact ⟨f x,fun u e => congrArg f (d.left.injective e).symm,
        fun v e => agree x v e.symm⟩
    exact ⟨g y,fun u e => (agree u y e).symm,
      fun v e => congrArg g (d.right.injective e).symm⟩
  choose F h using single
  exact ⟨F,fun x => (h _).1 x rfl,fun y => (h _).2 y rfl⟩

omit [MetricSpace Y] in
theorem paste_unique {G : M.Space → Y} (h : d.Pastes f g F) (h' : d.Pastes f g G) :
    F = G := by
  funext z
  rcases d.cases_point z with ⟨x,rfl⟩|⟨y,rfl⟩
  · exact (h.1 x).trans (h'.1 x).symm
  exact (h.2 y).trans (h'.2 y).symm

/-- Use the minimizing point on the seam. No additive or multiplicative loss. -/
theorem across_bound (h : d.Pastes f g F)
    (lf : ∀ x y, dist (f x) (f y) ≤ K * dist x y)
    (lg : ∀ x y, dist (g x) (g y) ≤ K * dist x y)
    (x : d.left.child.Space) (y : d.right.child.Space) :
    dist (F (d.left.embed x)) (F (d.right.embed y)) ≤
      K * dist (d.left.embed x) (d.right.embed y) := by
  obtain ⟨t,ht,eq⟩ := d.shortest_crossing x y
  let u := d.left.child.put (edgePoint 0 (j-i) t)
  let w := d.right.child.put (edgePoint 0 (n+1-(j-i)) (1-t))
  have same : d.left.embed u = d.right.embed w := (d.seam u w).mpr ⟨t,ht,rfl,rfl⟩
  have matchVal : f u = g w := by rw [← h.1,← h.2,same]
  rw [h.1,h.2,eq,acrossCost,mul_add]
  apply (dist_triangle (f x) (f u) (g y)).trans
  exact add_le_add (lf x u) (by rw [matchVal]; exact lg w y)

theorem paste_lipschitz (h : d.Pastes f g F)
    (lf : ∀ x y, dist (f x) (f y) ≤ K * dist x y)
    (lg : ∀ x y, dist (g x) (g y) ≤ K * dist x y) :
    ∀ x y, dist (F x) (F y) ≤ K * dist x y := by
  intro x y
  rcases d.cases_point x with ⟨u,rfl⟩|⟨u,rfl⟩ <;>
    rcases d.cases_point y with ⟨w,rfl⟩|⟨w,rfl⟩
  · rw [h.1,h.1,d.left_isometry.dist_eq]
    exact lf u w
  · exact d.across_bound h lf lg u w
  · rw [dist_comm,dist_comm (d.right.embed u)]
    exact d.across_bound h lf lg w u
  rw [h.2,h.2,d.right_isometry.dist_eq]
  exact lg u w

theorem seam_trace (h : d.Pastes f g F) (input : ChildInput d.left u)
    (lf : Realizes d.left.child (d.left.values v) (d.left.bounds u) K J f)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    F (M.put (edgePoint i j t)) = J.path (v (index n i)) (v (index n j)) t := by
  rw [← d.left.seam ht,h.1,d.left.base_trace input lf ht]

end Division

end UltrametricPotentials.Moments.Flip
