import PatternReduction
/-! Cost-preserving walk replacement for every pair of material points.
X is the common space with the two-face patch developed as one triangle.
The remaining cells F and their planar images are completely arbitrary. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Reduce
open Intrinsic Perturb Vary
open scoped Classical
variable {a b c d x y : Plane} {t s : ℝ} {Y : Type*} [MetricSpace Y] {f g : Plane → Y}

open Finset
variable {X : Type*} {D : X → Plane} {j : Plane → X} {u v : X} {r : ℝ}
  {F G : Finset (Set X)}

theorem overlap (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    tri a (point a b t) d ∩ tri (point a b t) b d = seg (point a b t) d := by
  ext x
  constructor
  · rintro ⟨l,w⟩
    obtain ⟨z,h,e⟩ := crossing ht l w
    rwa [← seg_self e]
  intro m
  exact ⟨edge₂ _ _ _ m,edge₃ _ _ _ (by rwa [seg_swap])⟩

theorem patch_union (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    tri a (point a b t) d ∪ tri (point a b t) b d = tri a b d := by
  have h : point a b t ∈ seg a b := ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩
  refine Set.Subset.antisymm (Set.union_subset (sub_tri h d) ?_) (fun _ m => cover_tri ht m)
  rw [swap_tri b (point a b t),swap_tri b a]
  exact sub_tri (by rwa [seg_swap]) d

theorem old_overlap (h : c ∈ seg a b) :
    tri a b c ∩ tri a d b = seg a b := by
  rw [flat_tri h,← rotate_tri a d b,swap_tri b d,rotate_tri a b d]
  exact Set.inter_eq_left.mpr (edge₁ _ _ _)

theorem replace_walk
    (step : ∀ W ∈ F, ∀ x ∈ W, ∀ y ∈ W,
      Vary.Path G D x y (length (D x) (D y))) (h : Vary.Path F D u v r) :
    Vary.Path G D u v r := by
  induction h with
  | start => exact .start
  | step _ m h k ih => exact ih.append (step _ m _ h _ k)

theorem redundant_walk {U W : Set X} (hw : W ∈ F) (sub : U ⊆ W) :
    Vary.Path (insert U F) D u v r ↔ Vary.Path F D u v r := by
  constructor
  · apply replace_walk
    intro A ha x hx y hy
    rcases mem_insert.mp ha with rfl|h
    · exact oneStep D hw (sub hx) (sub hy)
    exact oneStep D h hx hy
  exact replace_walk (fun _ h _ hx _ hy => oneStep D (mem_insert_of_mem h) hx hy)

def halves (F : Finset (Set X)) (j : Plane → X) (a b c d : Plane) :=
  insert (j '' tri a c d) (insert (j '' tri c b d) F)

theorem patch_step (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (dev : ∀ z ∈ tri a b d, D (j z) = z)
    (hx : x ∈ tri a b d) (hy : y ∈ tri a b d) :
    Vary.Path (halves F j a b (point a b t) d) D (j x) (j y) (length (D (j x)) (D (j y))) := by
  let S := tri a (point a b t) d
  let T := tri (point a b t) b d
  let K := halves F j a b (point a b t) d
  have m : j '' S ∈ K := mem_insert_self _ _
  have n : j '' T ∈ K := mem_insert_of_mem (mem_insert_self _ _)
  have cross (x) (l : x ∈ S) (y) (w : y ∈ T) :
      Vary.Path K D (j x) (j y) (length (D (j x)) (D (j y))) := by
    obtain ⟨z,h,e⟩ := crossing ht l w
    have hz : z ∈ S ∩ T := by rw [show S ∩ T = _ from overlap ht]; exact h
    have inc : S ∪ T = tri a b d := patch_union ht
    have split : length (D (j x)) (D (j z)) + length (D (j z)) (D (j y)) =
        length (D (j x)) (D (j y)) := by
      rw [dev x (by rw [← inc]; exact .inl l),dev y (by rw [← inc]; exact .inr w),
        dev z (by rw [← inc]; exact .inl hz.1)]
      exact len_split e
    rw [← split]
    exact (oneStep D m ⟨_,l,rfl⟩ ⟨_,hz.1,rfl⟩).append (oneStep D n ⟨_,hz.2,rfl⟩ ⟨_,w,rfl⟩)
  rcases cover_tri ht hx with l|l <;> rcases cover_tri ht hy with w|w
  · exact oneStep D m ⟨_,l,rfl⟩ ⟨_,w,rfl⟩
  · exact cross _ l _ w
  · rw [length_symmetric]; exact Collapse.reverse_path (cross _ w _ l)
  exact oneStep D n ⟨_,l,rfl⟩ ⟨_,w,rfl⟩

theorem halves_walk (ht : t ∈ Set.Ioo (0:ℝ) 1) (dev : ∀ z ∈ tri a b d, D (j z) = z) :
    Vary.Path (insert (j '' tri a b d) F) D u v r ↔
      Vary.Path (halves F j a b (point a b t) d) D u v r := by
  constructor
  · apply replace_walk
    intro W m x hx y hy
    rcases mem_insert.mp m with rfl|m
    · obtain ⟨x,hx,rfl⟩ := hx
      obtain ⟨y,hy,rfl⟩ := hy
      exact patch_step ht dev hx hy
    exact oneStep D (mem_insert_of_mem (mem_insert_of_mem m)) hx hy
  apply replace_walk
  intro W m x hx y hy
  have big := mem_insert_self (j '' tri a b d) F
  have incl := Set.image_mono (show tri a (point a b t) d ∪ tri (point a b t) b d ⊆
    tri a b d from (patch_union ht).subset) (f:=j)
  rw [Set.image_union] at incl
  rcases mem_insert.mp m with rfl|m
  · exact oneStep D big (incl (.inl hx)) (incl (.inl hy))
  rcases mem_insert.mp m with rfl|m
  · exact oneStep D big (incl (.inr hx)) (incl (.inr hy))
  exact oneStep D (mem_insert_of_mem m) hx hy

theorem flip_walk (ht : t ∈ Set.Ioo (0:ℝ) 1) (e : c = point a b t)
    (dev : ∀ z ∈ tri a b d, D (j z) = z) :
    Vary.Path (insert (j '' tri a b c) (insert (j '' tri a b d) F)) D u v r ↔
    Vary.Path (halves F j a b c d) D u v r := by
  subst c
  have sub : tri a b (point a b t) ⊆ tri a b d := by
    rw [flat_tri (show point a b t ∈ seg a b from ⟨_,⟨ht.1.le,ht.2.le⟩,rfl⟩)]
    exact edge₁ _ _ _
  exact (redundant_walk (mem_insert_self _ _) (Set.image_mono sub)).trans (halves_walk ht dev)

theorem flip_metric (ht : t ∈ Set.Ioo (0:ℝ) 1) (e : c = point a b t)
    (dev : ∀ z ∈ tri a b d, D (j z) = z) (F : Finset (Set X)) (u v : X) :
    travel (insert (j '' tri a b c) (insert (j '' tri a b d) F)) D u v =
      travel (halves F j a b c d) D u v := by
  unfold travel
  congr 1
  ext r
  exact flip_walk ht e dev

theorem delete_zero_metric (F : Finset (Set X)) (j : Plane → X) (D : X → Plane)
    (a c : Plane) (u v : X) {W : Set X} (hw : W ∈ F) (side : j '' seg a c ⊆ W) :
    travel (insert (j '' tri a a c) F) D u v = travel F D u v := by
  have h : tri a a c = seg a c := by rw [← rotate_tri,flat_tri (start _ _)]
  rw [h]
  unfold travel
  congr 1
  ext r
  exact redundant_walk hw side

end UltrametricPotentials.Moments.Reduce
