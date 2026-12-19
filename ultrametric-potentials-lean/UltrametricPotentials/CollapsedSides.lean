import LimitDescent

/-!
# Degenerate boundary data in Section 6.1

Collapsed corners must have equal labels. A side of zero length projects
to a single point for every parameter, including on the closing side.
These facts require no trace hypothesis on that particular side.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Perturb Vary Collapse Present Reduce Realize Finset Filter Topology

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {J : Set (ℕ × ℕ)}

variable {ψ : T.boundary.Space p → Weights q}

theorem projected_corners_eq (hi : i ≤ n) (hj : j ≤ n)
    (zero : cornerDist T.faces n p i j = 0) :
    projection T.boundary p (corner i) = projection T.boundary p (corner j) := by
  rw [projected _ _ (T.boundary.corner_in hi), projected _ _ (T.boundary.corner_in hj),
    T.boundary.projection_eq]
  exact zero

theorem QuotientWeights.same_label (h : QuotientWeights T D lab J p ψ)
    (hi : i ≤ n) (hj : j ≤ n) (zero : cornerDist T.faces n p i j = 0) :
    lab (index n i) = lab (index n j) := by
  have a := h.mark i hi
  rw [projected_corners_eq hi hj zero, h.mark j hj] at a
  have eq := congrFun a (lab (index n i))
  by_contra ne
  simp [UltrametricPotentials.vertex, ne] at eq

theorem collapsed_rim_project (s : RimSide n i j) (zero : cornerDist T.faces n p i j = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    projection T.boundary p (edgePoint i j t) = projection T.boundary p (corner i) := by
  have bounds : i ≤ n ∧ j ≤ n ∧ i ≠ j := by
    have size := T.boundary.size
    unfold RimSide at s
    omega
  obtain ⟨hi,hj,ne⟩ := bounds
  have cell : ∃ A ∈ T.faces, i ∈ A ∧ j ∈ A := by
    rcases s with ⟨rfl,le⟩ | ⟨rfl,rfl⟩
    · exact T.boundary.successive i le
    obtain ⟨A,m,a,b⟩ := T.split.base T.size
    exact ⟨A,m,b,a⟩
  obtain ⟨A,m,a,b⟩ := cell
  have same : p i = p j := by
    apply dist_eq_zero.mp
    exact le_antisymm ((prod_le_length _ _).trans_eq
      ((rim_distance T p s).symm.trans zero)) dist_nonneg
  rw [projected _ _ (rim_in_domain T s ht), projected _ _ (T.boundary.corner_in hi),
    T.boundary.projection_eq, same_face n p _ _ m
      (enlarge (edge_point ne ht) (pair_subset a b)) (corner_mem.mpr a)]
  change length (position p n (edgePoint i j t)) (position p n (corner i)) = 0
  rw [on_edge hi hj, position_corner _ hi, same]
  have e : point (p j) (p j) t = p j := by
    ext <;> simp only [point, Intrinsic.lin] <;> ring
  rw [e]
  simp [length, distSq]

theorem QuotientWeights.collapsed_rim (h : QuotientWeights T D lab J p ψ)
    (s : RimSide n i j) (zero : cornerDist T.faces n p i j = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ψ (projection T.boundary p (edgePoint i j t)) =
      lineWeights (lab (index n i)) (lab (index n j)) t := by
  have bounds : i ≤ n ∧ j ≤ n := by unfold RimSide at s; omega
  rw [collapsed_rim_project s zero ht, h.mark i bounds.1, h.same_label bounds.1 bounds.2 zero]
  funext k
  unfold lineWeights
  ring

end UltrametricPotentials.Moments.Flip
