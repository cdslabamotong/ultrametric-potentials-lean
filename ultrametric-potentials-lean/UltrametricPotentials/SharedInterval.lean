import CornerIntersections
/-! Every common point is between common corners. An unmarked one has a
whole relative neighborhood on the shared edge. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Realize
open Intrinsic Perturb Vary Collapse Present Reduce Finset
open scoped Classical
variable {n i j k l m r a b c d : ℕ} {K H : Faces} {A B I J : Finset ℕ}
    {x y : Node} {p : Config} {T : Pattern n} {t : ℝ}

theorem normal_line {a b z : Plane} (ne : a ≠ b) (t : ℝ) (e : z = point a b t) :
    ∃ N : Plane, 0 < Intrinsic.sq N ∧ ∀ q, dot N (rel z q) = area a b q := by
  let N : Plane := (a.2-b.2,b.1-a.1)
  have eq : Intrinsic.sq N = distSq a b := by simp only [N,Intrinsic.sq,dot,distSq]; ring
  refine ⟨N,?_,?_⟩
  · rw [eq,← length_sq]
    exact pow_pos (len_pos ne) _
  intro q
  simp only [N,e,dot,rel,area,Tight.orient,point,lin]
  ring

theorem open_segment {a b z : Plane} (ne : a ≠ b)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (e : z = point a b t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q, area a b q = 0 → distSq z q < δ^2 → q ∈ seg a b := by
  have pos := len_pos ne
  let δ := min (t * length a b) ((1-t) * length a b)
  have u : 0 < δ := lt_min (mul_pos ht.1 pos) (mul_pos (sub_pos.mpr ht.2) pos)
  refine ⟨δ,u,?_⟩
  intro q flat close
  have small : length z q < δ :=
    (sq_lt_sq₀ (Real.sqrt_nonneg _) u.le).mp (by change length z q ^ 2 < δ^2; rw [length_sq]; exact close)
  obtain ⟨s,rfl⟩ := line_param ne flat
  rw [e] at small
  refine ⟨s,⟨?_,?_⟩,rfl⟩
  · apply le_of_not_gt; intro h
    rw [length_symmetric,segment_length _ _ (h.trans ht.1).le] at small
    have l : δ ≤ t * length a b := min_le_left _ _
    nlinarith only [small,l,mul_neg_of_neg_of_pos h pos]
  apply le_of_not_gt; intro h
  rw [segment_length _ _ (ht.2.trans h).le] at small
  have l : δ ≤ (1-t) * length a b := min_le_right _ _
  nlinarith only [small,l,mul_lt_mul_of_pos_right h pos]

namespace Model
variable (M : Model n)
variable {u v z : M.Space} {U V : Set M.Space}

theorem inner_edge (ij : i < j) (jn : j ≤ n)
    (h : z ∈ M.tile {i,j}) (out : z ∉ M.marks) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, M.dev z = point (M.p i) (M.p j) t := by
  obtain ⟨t,ht,e⟩ := edge_param ij.ne (show M.raw z ∈ simplex {i,j} from h)
  have exclude (k) (hk : k ≤ n) (x : M.raw z = corner k) : False := by
    have u := M.raw_injective (x.trans (M.raw_mark hk).symm)
    exact out (u.symm ▸ M.mark_mem hk)
  refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,?_⟩
  · intro l
    apply exclude i (by omega)
    funext l₀; simp [e,← l,edgePoint]
  · intro l
    apply exclude j jn
    funext l₀; simp [e,l,edgePoint]
  rw [dev,e,on_edge (by omega) jn]

theorem edge_image_exact (h : Link M.pattern.faces i j) :
    M.dev '' M.tile {i,j} = seg (M.p i) (M.p j) := by
  have jn := M.link_bound h
  obtain ⟨ij,A,g,l,r⟩ := h
  have sub := pair_subset l r
  rw [← edge_image (by omega : i ≤ n) jn ij.ne M.p]
  ext q
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨M.raw z,hz,rfl⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨_,M.put_tile g sub hx,M.dev_put g (enlarge hx sub)⟩

theorem edge_ne (h : Link M.pattern.faces i j) : M.p i ≠ M.p j := by
  have jn := M.link_bound h
  obtain ⟨ij,A,g,l,r⟩ := h
  have inn := ij.le.trans jn
  have e := M.tile_dist g ((M.mark_tile inn).mpr l) ((M.mark_tile jn).mpr r)
  intro same
  rw [M.dev_mark inn,M.dev_mark jn,same,len_zero] at e
  exact ij.ne (M.distinct inn jn (dist_eq_zero.mp e))

theorem common (m : U ∈ M.faces) (g : V ∈ M.faces)
    (ne : U ≠ V) (hz : z ∈ U ∩ V) :
    ∃ a ∈ M.marks, ∃ b ∈ M.marks, a ∈ U ∩ V ∧ b ∈ U ∩ V ∧
      dist a b = dist a z + dist z b := by
  by_cases mark : z ∈ M.marks
  · exact ⟨z,mark,z,mark,hz,hz,by simp⟩
  obtain ⟨i,j,a,b,ij,jn,_,_,_,_,_,h,_,left,_,eq⟩ := M.shared_indices m g ne hz mark
  have inn := ij.le.trans jn
  have hi : M.mark i ∈ U ∩ V := by rw [eq,M.mark_tile inn]; simp
  have hj : M.mark j ∈ U ∩ V := by rw [eq,M.mark_tile jn]; simp
  obtain ⟨t,ht,e⟩ := M.inner_edge ij jn (eq ▸ hz) mark
  refine ⟨_,M.mark_mem inn,_,M.mark_mem jn,hi,hj,?_⟩
  subst U
  rw [M.tile_dist h hi.1 hj.1,M.tile_dist h hi.1 hz.1,M.tile_dist h hz.1 hj.1,
    M.dev_mark inn,M.dev_mark jn]
  exact (len_split ⟨t,⟨ht.1.le,ht.2.le⟩,e⟩).symm


end Model

end UltrametricPotentials.Moments.Realize
