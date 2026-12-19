import SplitRegions
/-! The two closed images cover the material disk and meet in precisely the common parametrized edge. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j k l m r a b : ℕ} {M : Model n} {H : Pattern n} {p : Config}
  {A B C : Arm (Fin (n+1))} {L R : Faces} {I J : Finset ℕ}

variable {T : Pattern m} {P : Pattern (j-i)} {Q : Pattern (n+1-(j-i))}
variable {t : ℝ}

theorem spread_edge (n a m k l : ℕ) (t : ℝ) :
    spread n a m (edgePoint k l t) =
      fun u => (1-t)*spread n a m (corner k) u + t*spread n a m (corner l) u := by
  funext u
  simp only [spread,edgePoint,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  split <;> simp

theorem reverse_point (i j : ℕ) (t : ℝ) : edgePoint i j t = edgePoint j i (1-t) := by
  funext x
  unfold edgePoint
  ring

theorem Part.seam (s : Part M a b T A) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    s.embed (s.child.put (edgePoint 0 m t)) = M.put (edgePoint a b t) := by
  obtain ⟨I,f,x,y⟩ := T.split.base T.size
  have g : edgePoint 0 m t ∈ domain T.faces :=
    ⟨I,f,enlarge (edge_point (by have := T.size; omega : 0 ≠ m) ht) (pair_subset x y)⟩
  have start : around n a 0 = a := by simp [around,s.start]
  have stop : around n a m = b := by
    rw [← visit_val s.start s.smaller.le,s.last]
    exact min_eq_left s.stop
  rw [Part.embed,s.child.raw_put g,spread_edge,s.toPiece.spread_corner (Nat.zero_le _),
    s.toPiece.spread_corner le_rfl,start,stop]
  rfl

theorem Decomposition.parts (d : Decomposition M.pattern M.p i j P Q) :
    ∃ C A B, Code (index n) 0 n M.pattern.faces C ∧
      Recut (outer (index n) n C) ⟨index n i,index n j,A,B⟩ ∧
      Part M i j P A ∧ Part M j i Q B := by
  obtain ⟨C,A,B,c,r,x,y⟩ := d.cut
  exact ⟨C,A,B,c,r,⟨x,fun _ h => d.cover ▸ mem_union_left _ h⟩,
    ⟨y,fun _ h => d.cover ▸ mem_union_right _ h⟩⟩

theorem Decomposition.regions (d : Decomposition M.pattern M.p i j P Q) :
    M.region (onArc n i P.faces) ∪ M.region (onArc n j Q.faces) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  obtain ⟨F,h,u⟩ := M.raw_mem z
  rw [← d.cover] at h
  rcases mem_union.mp h with x|y
  · exact Or.inl ⟨F,x,u⟩
  exact Or.inr ⟨F,y,u⟩

theorem Decomposition.intersection (d : Decomposition M.pattern M.p i j P Q) :
    M.region (onArc n i P.faces) ∩ M.region (onArc n j Q.faces) = M.tile {i,j} := by
  ext z
  constructor
  · rintro ⟨⟨I,h,u⟩,⟨J,g,v⟩⟩
    apply M.tile_mono (d.common h g)
    rw [← M.tile_inter]
    exact ⟨u,v⟩
  intro h
  obtain ⟨⟨I,l,u⟩,⟨J,r,v⟩⟩ := d.incident
  exact ⟨⟨I,l,M.tile_mono u h⟩,⟨J,r,M.tile_mono v h⟩⟩

/-- Both directions of the identification. A point common to the images
comes from the indicated local points, by injectivity of each embedding. -/
theorem Decomposition.seam_iff (d : Decomposition M.pattern M.p i j P Q)
    (l : Part M i j P A) (r : Part M j i Q B)
    (x : l.child.Space) (y : r.child.Space) :
    l.embed x = r.embed y ↔ ∃ t ∈ Set.Icc (0:ℝ) 1,
      x = l.child.put (edgePoint 0 (j-i) t) ∧
      y = r.child.put (edgePoint 0 (n+1-(j-i)) (1-t)) := by
  have eq (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      r.embed (r.child.put (edgePoint 0 (n+1-(j-i)) (1-t))) =
      M.put (edgePoint i j t) := by
    have rev : 1-t ∈ Set.Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    rw [r.seam rev,← reverse_point]
  constructor
  · intro h
    have z : l.embed x ∈ M.tile {i,j} := by
      rw [← d.intersection,← l.range,← r.range]
      exact ⟨⟨x,rfl⟩,⟨y,h.symm⟩⟩
    obtain ⟨t,ht,e⟩ := edge_param d.inner.edge.1.ne
      (show M.raw (l.embed x) ∈ simplex {i,j} from z)
    have u : l.embed x = M.put (edgePoint i j t) := by rw [← e,M.put_raw]
    exact ⟨t,ht,l.injective (u.trans (l.seam ht).symm),
      r.injective (h.symm.trans (u.trans (eq t ht).symm))⟩
  rintro ⟨t,ht,rfl,rfl⟩
  exact (l.seam ht).trans (eq t ht).symm

end UltrametricPotentials.Moments.Flip
