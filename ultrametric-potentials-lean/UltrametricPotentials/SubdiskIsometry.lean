import SeamShortcut
/-! Each side of an actual division carries the restriction of the parent metric, including with overlapping developments. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j k l m r a b : ℕ} {M : Model n} {H : Pattern n} {p : Config}
  {A B C : Arm (Fin (n+1))} {L R : Faces} {I J : Finset ℕ}

variable {T : Pattern m}

namespace Part
variable (s : Part M a b T A)

theorem preimage_face (f : I ∈ T.faces) {x : s.child.Space}
    (h : s.embed x ∈ M.tile (I.image (around n a))) : x ∈ s.child.tile I := by
  rw [← s.on_tile f] at h
  obtain ⟨y,u,e⟩ := h
  exact s.injective e ▸ u

theorem base_dist {x y : s.child.Space} (hx : s.embed x ∈ M.tile {a,b})
    (hy : s.embed y ∈ M.tile {a,b}) : dist (s.embed x) (s.embed y) = dist x y := by
  obtain ⟨J,f,sub⟩ := s.toPiece.base
  obtain ⟨I,u,rfl⟩ := mem_image.mp f
  exact s.face_dist u (s.preimage_face u (M.tile_mono sub hx))
    (s.preimage_face u (M.tile_mono sub hy))

theorem parent_face (h : I ∈ onArc n a T.faces) :
    ∃ U ∈ s.child.faces, M.tile I = s.embed '' U := by
  obtain ⟨J,g,rfl⟩ := mem_image.mp h
  exact ⟨_,s.child.tile_mem g,(s.on_tile g).symm⟩

theorem covered {U : Set s.child.Space} : s.embed '' U ⊆ Set.range s.embed :=
  fun _ h => by obtain ⟨x,_,e⟩ := h; exact ⟨x,e⟩

theorem cut_metric {O : Set M.Space}
    (cover : ∀ W ∈ M.faces, (∃ U ∈ s.child.faces, W = s.embed '' U) ∨ W ⊆ O)
    (meet : Set.range s.embed ∩ O = M.tile {a,b}) :
    CutMetric M.faces s.embed O := by
  refine ⟨s.injective,?_,?_⟩
  · intro W f
    rcases cover W f with ⟨U,g,e⟩|h
    · exact .inl ⟨U,e,(s.map_face g).2⟩
    exact .inr h
  intro u hu v hv
  apply s.base_dist
  · rw [← meet]; exact ⟨⟨u,rfl⟩,hu⟩
  rw [← meet]; exact ⟨⟨v,rfl⟩,hv⟩

theorem isometry_of_cut {O : Set M.Space} (h : CutMetric M.faces s.embed O) :
    Isometry s.embed :=
  isometry_iff_dist_eq.mpr fun x y =>
    le_antisymm (s.distance_le x y) (h.no_shortcut M.intrinsic x y)

theorem corner_eq (h : Isometry s.embed) (hk : k ≤ m) (hl : l ≤ m) :
    cornerDist T.faces m (place M.p ∘ visit n a) k l =
      cornerDist M.pattern.faces n M.p (around n a k) (around n a l) := by
  have eq := h.dist_eq (s.child.mark k) (s.child.mark l)
  rw [s.mark hk,s.mark hl,M.dist_mark (around_bound s.start (hk.trans s.smaller.le))
    (around_bound s.start (hl.trans s.smaller.le)),s.child.dist_mark hk hl] at eq
  exact eq.symm

end Part

namespace Division
variable (d : Division M i j)

theorem face_cases {W : Set M.Space} (h : W ∈ M.faces) :
    (∃ U ∈ d.left.child.faces, W = d.left.embed '' U) ∨
    (∃ V ∈ d.right.child.faces, W = d.right.embed '' V) := by
  obtain ⟨I,g,rfl⟩ := M.mem_faces.mp h
  rw [← d.partition.1] at g
  exact (mem_union.mp g).imp d.left.parent_face d.right.parent_face

theorem left_isometry : Isometry d.left.embed := by
  apply d.left.isometry_of_cut (O:=Set.range d.right.embed)
  refine d.left.cut_metric ?_ d.regions.2.2.2
  intro W h
  rcases d.face_cases h with u|⟨V,_,rfl⟩
  · exact .inl u
  exact .inr d.right.covered

theorem right_isometry : Isometry d.right.embed := by
  apply d.right.isometry_of_cut (O:=Set.range d.left.embed)
  apply d.right.cut_metric
  · intro W h
    rcases d.face_cases h with ⟨U,_,rfl⟩|v
    · exact .inr d.left.covered
    exact .inl v
  rw [Set.inter_comm,d.regions.2.2.2,pair_comm]

/-- For points on opposite sides, the distance is attained by crossing
at some point of the common material edge. -/
theorem crossing (x : d.left.child.Space) (y : d.right.child.Space) :
    ∃ z ∈ M.tile {i,j}, dist (d.left.embed x) (d.right.embed y) =
      dist (d.left.embed x) z + dist z (d.right.embed y) := by
  have sep : Separates M.faces (Set.range d.left.embed) (Set.range d.right.embed) := by
    refine ⟨_,_,Set.Subset.rfl,Set.Subset.rfl,rfl,?_⟩
    intro W g
    rcases d.face_cases g with ⟨U,_,rfl⟩|⟨V,_,rfl⟩
    · exact .inl d.left.covered
    exact .inr d.right.covered
  have compact : IsCompact (Set.range d.left.embed ∩ Set.range d.right.embed) := by
    rw [d.regions.2.2.2]
    obtain ⟨_,I,f,l,r⟩ := d.inner.edge
    exact M.compact_tile f (pair_subset l r)
  rw [← d.regions.2.2.2]
  exact sep.realize M.intrinsic compact ⟨x,rfl⟩ ⟨y,rfl⟩

end Division

end UltrametricPotentials.Moments.Flip
