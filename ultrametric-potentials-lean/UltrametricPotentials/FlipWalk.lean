import FlipGeometry
/-! Work on a common material space X. Restrict each planar triangle
to the chosen patch. Faces outside that patch are entirely arbitrary. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Reduce
open scoped Classical
variable {a b c d i j x y z : Plane} {s t u : ℝ} {w : Plane → ℝ}

open Finset
variable {X : Type*} {D : X → Plane} {U V S : Set X} {F : Finset (Set X)}
  {v r : X} {cost : ℝ}

def slice (D : X → Plane) (S : Set X) (a b c : Plane) := S ∩ D ⁻¹' tri a b c

def splitCells (F : Finset (Set X)) (D : X → Plane) (S : Set X) (a b c d : Plane) :=
  insert (slice D S a b c) (insert (slice D S a d b) F)

theorem patch_step (h : ConvexQuad a b c d) (im : D '' S = patch a b c d)
    (hv : v ∈ S) (hr : r ∈ S) :
    Vary.Path (splitCells F D S a b c d) D v r (length (D v) (D r)) := by
  let G := splitCells F D S a b c d
  have left : slice D S a b c ∈ G := mem_insert_self _ _
  have right : slice D S a d b ∈ G := mem_insert_of_mem (mem_insert_self _ _)
  have cross (v : X) (lv : v ∈ slice D S a b c) (r : X) (rr : r ∈ slice D S a d b) :
      Vary.Path G D v r (length (D v) (D r)) := by
    obtain ⟨z,hz,m⟩ := h.cross lv.2 rr.2
    rw [← h.toPairPos.shared] at hz
    have zin : z ∈ D '' S := by rw [im]; exact .inl hz.1
    obtain ⟨p,hp,rfl⟩ := zin
    rw [← len_split m]
    exact (oneStep D left lv ⟨hp,hz.1⟩).append (oneStep D right ⟨hp,hz.2⟩ rr)
  have cover (x : X) (hx : x ∈ S) : x ∈ slice D S a b c ∨ x ∈ slice D S a d b := by
    have m : D x ∈ patch a b c d := im ▸ Set.mem_image_of_mem D hx
    exact m.elim (fun e => .inl ⟨hx,e⟩) (fun e => .inr ⟨hx,e⟩)
  rcases cover v hv with p|p <;> rcases cover r hr with q|q
  · exact oneStep D left p q
  · exact cross v p r q
  · rw [length_symmetric]; exact Collapse.reverse_path (cross r q v p)
  exact oneStep D right p q

theorem patch_walk (h : ConvexQuad a b c d) (im : D '' S = patch a b c d) :
    Vary.Path (insert S F) D v r cost ↔
      Vary.Path (splitCells F D S a b c d) D v r cost := by
  constructor
  · apply replace_walk
    intro W m x hx y hy
    rcases mem_insert.mp m with rfl|m
    · exact patch_step h im hx hy
    exact oneStep D (mem_insert_of_mem (mem_insert_of_mem m)) hx hy
  apply replace_walk
  intro W m x hx y hy
  rcases mem_insert.mp m with rfl|m
  · exact oneStep D (mem_insert_self _ _) hx.1 hy.1
  rcases mem_insert.mp m with rfl|m
  · exact oneStep D (mem_insert_self _ _) hx.1 hy.1
  exact oneStep D (mem_insert_of_mem m) hx hy

theorem convex_flip_walk (h : ConvexQuad a b c d) (im : D '' S = patch a b c d) :
    Vary.Path (splitCells F D S a b c d) D v r cost ↔
      Vary.Path (splitCells F D S d c a b) D v r cost :=
  (patch_walk h im).symm.trans (patch_walk h.other (im.trans h.same_patch))

theorem convex_flip_metric (h : ConvexQuad a b c d) (im : D '' S = patch a b c d)
    (F : Finset (Set X)) (v r : X) :
    travel (splitCells F D S a b c d) D v r =
      travel (splitCells F D S d c a b) D v r := by
  unfold travel
  congr 1
  ext cost
  exact convex_flip_walk h im

theorem patch_injective (h : PairPos a b c d)
    (iu : Set.InjOn D U) (iv : Set.InjOn D V) (lu : D '' U = tri a b c)
    (rv : D '' V = tri a d b) (side : seg a b ⊆ D '' (U ∩ V)) :
    Set.InjOn D (U ∪ V) := by
  have cross (v : X) (hv : v ∈ U) (r : X) (hr : r ∈ V) (e : D v = D r) : v = r := by
    have m : D v ∈ seg a b := by
      rw [← h.shared,← lu,← rv]
      exact ⟨⟨_,hv,rfl⟩,⟨_,hr,e.symm⟩⟩
    obtain ⟨z,⟨l,k⟩,w⟩ := side m
    exact (iu hv l w.symm).trans (iv k hr (w.trans e))
  rintro v (p|p) r (q|q) e
  · exact iu p q e
  · exact cross v p r q e
  · exact (cross r q v p e.symm).symm
  exact iv p q e

theorem recover_slice (inj : Set.InjOn D S) (sub : U ⊆ S)
    (im : D '' U = tri a b c) : slice D S a b c = U := by
  ext x
  constructor
  · rintro ⟨hx,e⟩
    have m : D x ∈ D '' U := by rw [im]; exact e
    obtain ⟨y,hy,f⟩ := m
    exact (inj (sub hy) hx f) ▸ hy
  intro hx
  exact ⟨sub hx,show D x ∈ tri a b c from im ▸ Set.mem_image_of_mem D hx⟩

theorem replace_pair (h : ConvexQuad a b c d)
    (iu : Set.InjOn D U) (iv : Set.InjOn D V) (lu : D '' U = tri a b c)
    (rv : D '' V = tri a d b) (side : seg a b ⊆ D '' (U ∩ V))
    (F : Finset (Set X)) (v r : X) :
    travel (insert U (insert V F)) D v r =
      travel (splitCells F D (U ∪ V) d c a b) D v r := by
  have inj := patch_injective h.toPairPos iu iv lu rv side
  have im : D '' (U ∪ V) = patch a b c d := by rw [Set.image_union,lu,rv]; rfl
  have e := convex_flip_metric h im F v r
  rw [splitCells,recover_slice inj Set.subset_union_left lu,
    recover_slice inj Set.subset_union_right rv] at e
  exact e

end UltrametricPotentials.Moments.Flip
