import SubdiskIsometry
/-! For opposite pieces, express the parent distance as an attained minimum using only the two child metrics. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j k l m r a b : ℕ} {M : Model n} {H : Pattern n} {p : Config}
  {A B C : Arm (Fin (n+1))} {L R : Faces} {I J : Finset ℕ}

namespace Division
variable (d : Division M i j)

/-- The parameter starts at i in the first disk and at j in the second. -/
def acrossCost (x : d.left.child.Space) (y : d.right.child.Space) (t : ℝ) :=
  dist x (d.left.child.put (edgePoint 0 (j-i) t)) +
  dist (d.right.child.put (edgePoint 0 (n+1-(j-i)) (1-t))) y

theorem via_edge (x : d.left.child.Space) (y : d.right.child.Space) (t : ℝ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    d.acrossCost x y t =
      dist (d.left.embed x) (M.put (edgePoint i j t)) +
      dist (M.put (edgePoint i j t)) (d.right.embed y) := by
  have rev : 1-t ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  rw [acrossCost,← d.left_isometry.dist_eq,← d.right_isometry.dist_eq,
    d.left.seam ht,d.right.seam rev,← reverse_point]

theorem shortest_crossing (x : d.left.child.Space) (y : d.right.child.Space) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, dist (d.left.embed x) (d.right.embed y) =
      d.acrossCost x y t := by
  obtain ⟨z,hz,eq⟩ := d.crossing x y
  obtain ⟨t,ht,e⟩ := edge_param d.inner.edge.1.ne (show M.raw z ∈ simplex {i,j} from hz)
  refine ⟨t,ht,?_⟩
  rw [d.via_edge x y t ht,← e,M.put_raw]
  exact eq

theorem distance_formula (x : d.left.child.Space) (y : d.right.child.Space) :
    IsLeast (d.acrossCost x y '' Set.Icc (0:ℝ) 1)
      (dist (d.left.embed x) (d.right.embed y)) := by
  obtain ⟨t,ht,h⟩ := d.shortest_crossing x y
  refine ⟨⟨t,ht,h.symm⟩,?_⟩
  rintro _ ⟨s,hs,rfl⟩
  rw [d.via_edge x y s hs]
  exact dist_triangle _ _ _

end Division

end UltrametricPotentials.Moments.Flip
