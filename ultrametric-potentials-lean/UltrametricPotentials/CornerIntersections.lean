import RealizedLengths
/-! Recover intersections from support, rather than planar coincidence. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Realize
open Intrinsic Perturb Vary Collapse Present Reduce Finset
open scoped Classical
variable {n i j k l m r a b c d : ℕ} {K H : Faces} {A B I J : Finset ℕ}
    {x y : Node} {p : Config} {T : Pattern n} {t : ℝ}

theorem single_support (h : x ∈ simplex {i}) : x = corner i := by
  have e := h.2.1
  rw [sum_singleton] at e
  funext j
  by_cases z : j = i
  · simp [z,corner,e]
  simp [corner,z,h.2.2 _ (by simpa)]

theorem pair_subset (u : i ∈ A) (v : j ∈ A) : ({i,j} : Finset ℕ) ⊆ A := by
  intro t ht
  rcases mem_insert.mp ht with rfl|h
  · exact u
  rwa [mem_singleton.mp h]

theorem order_area (pos : StrictFaces K p) (h : ({i,j,k} : Finset ℕ) ∈ K)
    (ij : i < j) (ki : k ≠ i) (kj : k ≠ j) :
    (i < k ∧ k < j → area (p i) (p j) (p k) < 0) ∧
    (¬ (i < k ∧ k < j) → 0 < area (p i) (p j) (p k)) := by
  constructor
  · rintro ⟨ik,kj⟩
    rw [flipRight,neg_lt_zero]
    exact pos i k j ik kj (by rw [pair_comm k j]; exact h)
  intro u
  rcases (show k < i ∨ j < k by omega) with z|z
  · rw [rotate (p k) (p i) (p j)]
    exact pos k i j z ij (by
      rw [Finset.insert_comm k i,pair_comm k j]
      exact h)
  exact pos i j k ij z h

theorem area_ne (pos : StrictFaces K p) (h : ({i,j,k} : Finset ℕ) ∈ K)
    (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) : area (p i) (p j) (p k) ≠ 0 := by
  have go {i j k : ℕ} (e : ({i,j,k} : Finset ℕ) ∈ K) (v : i < j) (a : k ≠ i) (b : k ≠ j) :
      area (p i) (p j) (p k) ≠ 0 := by
    by_cases z : i < k ∧ k < j
    · exact ((order_area pos e v a b).1 z).ne
    exact ((order_area pos e v a b).2 z).ne'
  rcases lt_or_gt_of_ne ij with e|e
  · exact go h e ki kj
  rw [flip,neg_ne_zero]
  exact go (by rw [Finset.insert_comm j i]; exact h) e kj ki

namespace Model
variable (M : Model n)
variable {u v z : M.Space} {U V : Set M.Space}

theorem extreme (m : U ∈ M.faces) {x y z : M.Space}
    (cx : x ∈ M.marks) (cy : y ∈ M.marks) (cz : z ∈ M.marks)
    (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y) : area (M.dev x) (M.dev y) (M.dev z) ≠ 0 := by
  obtain ⟨A,h,rfl⟩ := M.mem_faces.mp m
  obtain ⟨i,hi,rfl⟩ := M.mem_marks.mp cx
  obtain ⟨j,hj,rfl⟩ := M.mem_marks.mp cy
  obtain ⟨k,hk,rfl⟩ := M.mem_marks.mp cz
  have ij : i ≠ j := fun e => xy (congrArg M.mark e)
  have ki : k ≠ i := fun e => zx (congrArg M.mark e)
  have kj : k ≠ j := fun e => zy (congrArg M.mark e)
  have sub : ({i,j,k} : Finset ℕ) ⊆ A := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact (M.mark_tile hi).mp hx
    · exact (M.mark_tile hj).mp hy
    exact (M.mark_tile hk).mp hz
  have eq := eq_of_subset_of_card_le sub (by
    rw [face_card M.pattern.split h]
    simp [ij,ki.symm,kj.symm])
  rw [M.dev_mark hi,M.dev_mark hj,M.dev_mark hk]
  exact area_ne M.pos (by rwa [eq]) ij ki kj

theorem supported_pair (h : z ∈ M.tile I) (out : z ∉ M.marks)
    (sub : I ⊆ vertices n) : ∃ i j, i < j ∧ i ∈ I ∧ j ∈ I := by
  have hx : M.raw z ∈ simplex I := h
  obtain ⟨i,hi,_⟩ := exists_ne_zero_of_sum_ne_zero (hx.2.1.trans_ne one_ne_zero)
  by_cases other : ∃ j ∈ I, j ≠ i
  · obtain ⟨j,hj,e⟩ := other
    rcases lt_or_gt_of_ne e with l|l
    · exact ⟨j,i,l,hj,hi⟩
    exact ⟨i,j,l,hi,hj⟩
  have inn := mem_vertices.mp (sub hi)
  have y : M.raw z ∈ simplex {i} :=
    supported hx (fun j hj _ => mem_singleton.mpr (by by_contra e; exact other ⟨j,hj,e⟩))
  have eq := M.raw_injective ((single_support y).trans (M.raw_mark inn).symm)
  exact (out (eq.symm ▸ M.mark_mem inn)).elim

theorem shared_indices (m : U ∈ M.faces) (g : V ∈ M.faces)
    (ne : U ≠ V) (hz : z ∈ U ∩ V) (out : z ∉ M.marks) :
    ∃ i j a b, i < j ∧ j ≤ n ∧ a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j ∧ a ≠ b ∧
      {i,j,a} ∈ M.pattern.faces ∧ {i,j,b} ∈ M.pattern.faces ∧
      U = M.tile {i,j,a} ∧ V = M.tile {i,j,b} ∧ U ∩ V = M.tile {i,j} := by
  obtain ⟨A,hA,rfl⟩ := M.mem_faces.mp m
  obtain ⟨B,hB,rfl⟩ := M.mem_faces.mp g
  rw [M.tile_inter] at hz
  obtain ⟨i,j,ij,u,v⟩ := M.supported_pair hz out (Finset.Subset.trans inter_subset_left
    (M.pattern.face_bound hA))
  obtain ⟨iA,iB⟩ := mem_inter.mp u
  obtain ⟨jA,jB⟩ := mem_inter.mp v
  have jn := mem_vertices.mp (M.pattern.face_bound hA jA)
  obtain ⟨a,ai,aj,rfl⟩ := third_corner M.pattern.split hA ij iA jA
  obtain ⟨b,bi,bj,rfl⟩ := third_corner M.pattern.split hB ij iB jB
  have ab : a ≠ b := by rintro rfl; exact ne rfl
  refine ⟨i,j,a,b,ij,jn,ai,aj,bi,bj,ab,hA,hB,rfl,rfl,?_⟩
  rw [M.tile_inter]
  apply congrArg M.tile
  ext k
  simp only [mem_inter,mem_insert,mem_singleton]
  omega

end Model

end UltrametricPotentials.Moments.Realize
