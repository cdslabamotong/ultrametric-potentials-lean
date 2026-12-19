import QuotientTiles
/-!
# A cut still separates the metric quotient

Use a complete ambient walk before passing to the quotient. Its last step
either ends on the cut or propagates an earlier crossing. Minimization
on the projected edge then gives an exact crossing for quotient points.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Realize.QuotientDisk
open Intrinsic Perturb Vary Collapse Present Reduce Finset Filter Topology
open scoped Classical
variable {n l m r : ℕ} {T : Pattern n} {p : Config}
  {A I : Finset ℕ} {x y : Node} {K H : Faces}

def exterior (n l r : ℕ) : Finset ℕ := vertices n \ Ioo l r

theorem exterior_mem {i : ℕ} : i ∈ exterior n l r ↔ i ≤ n ∧ ¬ (l < i ∧ i < r) := by
  simp only [exterior,mem_sdiff,mem_vertices,mem_Ioo]

theorem shared (hx : x ∈ simplex (exterior n l r)) (hy : x ∈ simplex (Icc l r)) :
    x ∈ simplex {l,r} := by
  apply supported hx
  intro i hi nz
  have inside : i ∈ Icc l r := by by_contra e; exact nz (hy.2.2 i e)
  rw [mem_Icc] at inside
  rw [exterior_mem] at hi
  simp only [mem_insert,mem_singleton]
  omega

theorem cover (link : Link T.faces l r) (h : A ∈ T.faces) :
    A ⊆ exterior n l r ∨ A ⊆ Icc l r := by
  by_cases inside : ∃ i ∈ A, l < i ∧ i < r
  · obtain ⟨i,m,u,v⟩ := inside
    exact .inr (fun _ j => mem_Icc.mpr (confines T.split link h m u v j))
  exact .inl (fun i m => exterior_mem.mpr
    ⟨mem_vertices.mp (T.face_bound h m),fun e => inside ⟨i,m,e⟩⟩)

theorem walk_cross (link : Link T.faces l r) (hx : x ∈ simplex (exterior n l r))
    {s : ℝ} (w : Vary.Path (cells T.faces) (position p n) x y s)
    (hy : y ∈ simplex (Icc l r)) :
    ∃ z ∈ tile T p {l,r}, dist (projection T.boundary p x) z +
      dist z (projection T.boundary p y) ≤ s := by
  induction w with
  | start => exact ⟨_,⟨x,shared hx hy,rfl⟩,by simp⟩
  | @step a b c W w m ha hb ih =>
    obtain ⟨A,h,rfl⟩ := mem_image.mp m
    rcases cover link h with u|v
    · refine ⟨_,⟨b,shared (enlarge hb u) hy,rfl⟩,?_⟩
      have e := (project_local T.boundary p).walk
        (w.step (mem_image_of_mem simplex h) ha hb)
      rwa [dist_self,add_zero,← one_mul (c + _)]
    obtain ⟨z,hz,e⟩ := ih (enlarge ha v)
    refine ⟨z,hz,?_⟩
    have d := dist_triangle z (projection T.boundary p a) (projection T.boundary p b)
    rw [face_dist h ha hb] at d
    exact (add_le_add le_rfl d).trans (by rw [← add_assoc]; exact add_le_add e le_rfl)

/-- Minimizing over the image of the abstract edge handles zero-length
seams and identifications between points with different representatives. -/
theorem crossing (link : Link T.faces l r) (dx : x ∈ domain T.faces)
    (dy : y ∈ domain T.faces) (hx : x ∈ simplex (exterior n l r))
    (hy : y ∈ simplex (Icc l r)) :
    ∃ z ∈ tile T p {l,r}, dist (projection T.boundary p x) (projection T.boundary p y) =
      dist (projection T.boundary p x) z + dist z (projection T.boundary p y) := by
  have e : IsCompact (tile T p {l,r}) := by
    obtain ⟨_,A,h,lo,hi⟩ := link
    apply compact_tile h
    exact insert_subset_iff.mpr ⟨lo,singleton_subset_iff.mpr hi⟩
  have ne : (tile T p {l,r}).Nonempty :=
    ⟨_,⟨corner l,corner_mem.mpr (by simp),rfl⟩⟩
  let f := projection T.boundary p
  obtain ⟨z,hz,best⟩ := e.exists_isMinOn ne (f := fun a => dist (f x) a + dist a (f y))
    ((continuous_const.dist continuous_id).add (continuous_id.dist continuous_const)).continuousOn
  refine ⟨z,hz,le_antisymm (dist_triangle _ _ _) ?_⟩
  conv_rhs => rw [projected _ _ dx,projected _ _ dy]
  apply le_csInf (show {s | Vary.Path (cells T.faces) (position p n) x y s}.Nonempty from
    T.boundary.join dx dy _)
  intro s w
  obtain ⟨a,ha,h⟩ := walk_cross link hx w hy
  exact (best ha).trans h

/-- The intersection is exactly the projected edge. For the difficult
inclusion, use the zero distance between the two copies of the point. -/
theorem seam (link : Link T.faces l r) {U V : Set Node}
    (du : U ⊆ domain T.faces) (dv : V ⊆ domain T.faces)
    (hu : U ⊆ simplex (exterior n l r)) (hv : V ⊆ simplex (Icc l r))
    (su : simplex {l,r} ⊆ U) (sv : simplex {l,r} ⊆ V) :
    Seam (projection T.boundary p '' U) (projection T.boundary p '' V) := by
  let f := projection T.boundary p
  have sub : tile T p {l,r} ⊆ (f '' U) ∩ (f '' V) :=
    Set.subset_inter (Set.image_mono su) (Set.image_mono sv)
  constructor
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,e⟩ := crossing (p := p) link (du hx) (dv hy) (hu hx) (hv hy)
    exact ⟨z,sub hz,e⟩
  have eq : (f '' U) ∩ (f '' V) = tile T p {l,r} := by
    apply Set.Subset.antisymm _ sub
    rintro _ ⟨⟨x,hx,rfl⟩,⟨y,hy,h⟩⟩
    obtain ⟨z,hz,e⟩ := crossing (p := p) link (du hx) (dv hy) (hu hx) (hv hy)
    change dist (f x) (f y) = dist (f x) z + dist z (f y) at e
    rw [h,dist_self,dist_comm z] at e
    have ez : f x = z := dist_eq_zero.mp (by linarith only [e])
    rwa [ez]
  obtain ⟨_,A,h,lo,hi⟩ := link
  have edge : ({l,r} : Finset ℕ) ⊆ A :=
    insert_subset_iff.mpr ⟨lo,singleton_subset_iff.mpr hi⟩
  intro a ha b hb t ht
  obtain ⟨z,hz,e,_⟩ := tile_piece h edge a (eq ▸ ha) b (eq ▸ hb) t ht
  exact ⟨z,sub hz,e⟩

end UltrametricPotentials.Moments.Realize.QuotientDisk
