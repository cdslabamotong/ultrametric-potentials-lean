import LiftPlane

/-! Comparisons of affine functions on convex hulls, including equality. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Delaunay
open Moments EligibleGraph Finset
open scoped Classical

variable {n : ℕ} {p : Sites n} {h w : Fin n → ℝ} {i j k l : Fin n}
  {f g : Plane → ℝ} {X : Plane} {S T : Set (Fin n)}

def cell (p : Sites n) (S : Set (Fin n)) : Set Plane := convexHull ℝ (p '' S)

theorem cell_mono (p : Sites n) (m : S ⊆ T) : cell p S ⊆ cell p T :=
  convexHull_mono (Set.image_mono m)

theorem cell_subset (p : Sites n) (S : Set (Fin n)) :
    cell p S ⊆ convexHull ℝ (Set.range p) :=
  convexHull_mono (Set.image_subset_range p S)

theorem in_cell (p : Sites n) (m : i ∈ S) : p i ∈ cell p S :=
  subset_convexHull ℝ _ (Set.mem_image_of_mem _ m)

theorem cell_pair (p : Sites n) (i j : Fin n) :
    cell p {i,j} = segment ℝ (p i) (p j) := by
  rw [cell,Set.image_pair,convexHull_pair]

/-- An affine inequality propagates from the generators to their hull.
A convex set containing every equality generator contains the full equality locus. -/
theorem Flat.compare (u : Flat f) (v : Flat g) {A B : Set Plane} (cv : Convex ℝ B)
    (test : ∀ x ∈ A, f x ≤ g x ∧ (f x = g x → x ∈ B)) (m : X ∈ convexHull ℝ A) :
    f X ≤ g X ∧ (f X = g X → X ∈ B) := by
  let D := {x | f x ≤ g x ∧ (f x = g x → x ∈ B)}
  have c : Convex ℝ D := by
    apply convex_iff_openSegment_subset.mpr
    rintro a ⟨ha,ea⟩ b ⟨hb,eb⟩ x hx
    obtain ⟨t,ht,rfl⟩ := mem_open_iff.mp hx
    have pos := sub_pos.mpr ht.2
    have left := mul_le_mul_of_nonneg_left ha pos.le
    have right := mul_le_mul_of_nonneg_left hb ht.1.le
    simp only [D,Set.mem_setOf_eq,u.along,v.along]
    refine ⟨add_le_add left right,fun e => ?_⟩
    have ma := ea (ha.eq_or_lt.resolve_right fun h =>
      (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h pos) right).ne e)
    have mb := eb (hb.eq_or_lt.resolve_right fun h =>
      (add_lt_add_of_le_of_lt left (mul_lt_mul_of_pos_left h ht.1)).ne e)
    exact convex_iff_openSegment_subset.mp cv ma mb hx
  exact convexHull_min (show A ⊆ D from fun x => test x) c m

theorem Flat.positive_site (u : Flat f) (m : X ∈ convexHull ℝ (Set.range p)) (d : 0 < f X) :
    ∃ a, 0 < f (p a) := by
  by_contra! no
  have h := u.compare (flat_const 0) (convex_univ : Convex ℝ (Set.univ : Set Plane))
    (A := Set.range p) (by rintro _ ⟨a,rfl⟩; exact ⟨no a,fun _ => Set.mem_univ _⟩) m
  exact not_lt_of_ge h.1 d

theorem tri_subset (p : Sites n) (i j k : Fin n) :
    Reduce.tri (p i) (p j) (p k) ⊆ cell p {i,j,k} := by
  rintro _ ⟨s,t,hs,ht,st,rfl⟩
  have a : p i ∈ cell p {i,j,k} := in_cell p (by simp)
  have b : p j ∈ cell p {i,j,k} := in_cell p (by simp)
  have c : p k ∈ cell p {i,j,k} := in_cell p (by simp)
  have cv : Convex ℝ (cell p {i,j,k}) := convex_convexHull ℝ _
  by_cases z : t = 1
  · have u : s = 0 := by linarith
    simpa only [u,z,Vary.mix3,sub_zero,sub_self,zero_mul,zero_add,one_mul,Prod.mk.eta] using c
  have d : 0 < 1-t := sub_pos.mpr (lt_of_le_of_ne (by linarith) z)
  have h : interpolate (p i) (p j) (s/(1-t)) ∈ cell p {i,j,k} :=
    cv.segment_subset a b (mem_segment_iff.mpr
      ⟨_,⟨div_nonneg hs d.le,(div_le_one d).mpr (by linarith)⟩,rfl⟩)
  have eq : interpolate (interpolate (p i) (p j) (s/(1-t))) (p k) t =
      Vary.mix3 (p i) (p j) (p k) s t := by
    ext <;> simp only [interpolate,Vary.mix3] <;> field_simp [d.ne'] <;> ring_nf <;> simp
  exact cv.segment_subset h c (mem_segment_iff.mpr ⟨_,⟨ht,by linarith⟩,eq⟩)

theorem cell_triangle (pos : 0 < area (p i) (p j) (p k)) :
    cell p {i,j,k} = Reduce.tri (p i) (p j) (p k) := by
  refine Set.Subset.antisymm ?_ (tri_subset _ _ _ _)
  have edge (a b : Plane) (d : ∀ l ∈ ({i,j,k} : Set (Fin n)), 0 ≤ area a b (p l))
      (X : Plane) (m : X ∈ cell p {i,j,k}) : 0 ≤ area a b X := by
    exact ((flat_const 0).compare (flat_area a b)
      (convex_univ : Convex ℝ (Set.univ : Set Plane))
      (by rintro _ ⟨l,hl,rfl⟩; exact ⟨d l hl,fun _ => Set.mem_univ _⟩) m).1
  intro x m
  have r : 0 ≤ area (p j) (p k) (p i) := by rw [rotate]; exact pos.le
  have s : 0 ≤ area (p k) (p i) (p j) := by rw [← rotate (p k)]; exact pos.le
  have u := pos.le
  apply (Flip.tri_test pos).mpr
  refine ⟨edge _ _ ?_ _ m,edge _ _ ?_ _ m,edge _ _ ?_ _ m⟩ <;>
    intro l h <;> rcases (show l = i ∨ l = j ∨ l = k from h) with rfl|rfl|rfl <;>
    first | assumption | simp only [repeatLeft,repeatRight,le_refl]

end UltrametricPotentials.Delaunay
