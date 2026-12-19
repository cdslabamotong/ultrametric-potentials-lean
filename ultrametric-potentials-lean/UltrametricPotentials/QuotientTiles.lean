import PositiveRealization
/-!
# Projected faces of an arbitrary presentation

We keep the quotient metric, including for collinear and constant faces.
A representative is used only inside a face. No inverse to the quotient
projection is needed.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Realize.QuotientDisk
open Intrinsic Perturb Vary Collapse Present Reduce Finset Filter Topology
open scoped Classical
variable {n l m r : ℕ} {T : Pattern n} {p : Config}
  {A I : Finset ℕ} {x y : Node} {K H : Faces}

def tile (T : Pattern n) (p : Config) (I : Finset ℕ) :=
  projection T.boundary p '' simplex I

theorem face_dist (h : A ∈ T.faces) (hx : x ∈ simplex A) (hy : y ∈ simplex A) :
    dist (projection T.boundary p x) (projection T.boundary p y) =
      length (position p n x) (position p n y) := by
  rw [projected _ _ ⟨A,h,hx⟩,projected _ _ ⟨A,h,hy⟩]
  exact T.boundary.face_distance p h _ _ hx hy

theorem compact_tile (h : A ∈ T.faces) (sub : I ⊆ A) : IsCompact (tile T p I) := by
  apply (simplex_compact I).image_of_continuousOn
  intro x hx
  apply tendsto_iff_dist_tendsto_zero.mpr
  have c := (coordinate_distance p n (position p n x)).tendsto x
  rw [len_zero] at c
  apply (tendsto_nhdsWithin_of_tendsto_nhds c).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (face_dist h (enlarge hy sub) (enlarge hx sub)).symm

/-- The quadratic identity holds even on an edge collapsed to a point. -/
theorem tile_piece (h : A ∈ T.faces) (sub : I ⊆ A) : Intrinsic.Piece (tile T p I) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ t ht
  let w : Node := fun i => (1-t)*x i+t*y i
  have hw : w ∈ simplex I := simplex_mix hx hy ht
  let f := projection T.boundary p
  have eq (z : Node) (hz : z ∈ simplex I) :
      dist (f z) (f w)^2 = (1-t)*dist (f z) (f x)^2 + t*dist (f z) (f y)^2 -
        t*(1-t)*dist (f x) (f y)^2 := by
    have d {a b : Node} (u : a ∈ simplex I) (v : b ∈ simplex I) :
        dist (f a) (f b)^2 = distSq (position p n a) (position p n b) := by
      unfold f
      rw [face_dist h (enlarge u sub) (enlarge v sub),length_sq]
    rw [d hz hw,d hz hx,d hz hy,d hx hy,place_sum p n x y w t (fun _ => rfl)]
    exact chord_identity _ _ _ _
  refine ⟨f w,⟨w,hw,rfl⟩,⟨?_,?_⟩,?_⟩
  · apply (sq_eq_sq₀ dist_nonneg (mul_nonneg ht.1 dist_nonneg)).mp
    change dist (f x) (f w)^2 = (t*dist (f x) (f y))^2
    rw [eq x hx,dist_self]; ring
  · apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) dist_nonneg)).mp
    change dist (f w) (f y)^2 = ((1-t)*dist (f x) (f y))^2
    rw [dist_comm,eq y hy,dist_self,dist_comm (f y) (f x)]; ring
  rintro _ ⟨z,hz,rfl⟩
  exact (eq z hz).le

theorem full (T : Pattern n) (p : Config) :
    projection T.boundary p '' domain T.faces = Set.univ := by
  apply Set.eq_univ_of_forall
  intro u
  obtain ⟨a,rfl⟩ := T.boundary.projection_onto p u
  exact ⟨a.val,a.property,projected _ _ a.property⟩

theorem compact (T : Pattern n) (p : Config) :
    IsCompact (Set.univ : Set (T.boundary.Space p)) := by
  have eq : (Set.univ : Set (T.boundary.Space p)) = ⋃ A : ↥T.faces, tile T p A.val := by
    rw [← full]
    ext u
    constructor
    · rintro ⟨x,⟨A,h,hx⟩,rfl⟩
      exact Set.mem_iUnion.mpr ⟨⟨A,h⟩,x,hx,rfl⟩
    intro hu
    obtain ⟨A,x,hx,rfl⟩ := Set.mem_iUnion.mp hu
    exact ⟨x,⟨A,A.property,hx⟩,rfl⟩
  rw [eq]
  exact isCompact_iUnion fun A => compact_tile A.property (Finset.Subset.refl _)

end UltrametricPotentials.Moments.Realize.QuotientDisk
