import PolygonIncidence
/-! Splitting a polygon along any listed edge gives a separation of the
entire face family. The cut is a compact convex interval in the quotient. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Realize
open Intrinsic Perturb Vary Collapse Present Reduce Finset
open scoped Classical
variable {n i j k l m r a b c d : ℕ} {K H : Faces} {A B I J : Finset ℕ}
    {x y : Node} {p : Config} {T : Pattern n} {t : ℝ}

namespace Model
variable (M : Model n)
variable {u v z : M.Space} {U V : Set M.Space}

def outside (_M : Model n) (l r : ℕ) : Finset ℕ := vertices n \ Ioo l r

theorem outside_mem : i ∈ M.outside l r ↔ i ≤ n ∧ ¬ (l < i ∧ i < r) := by
  simp only [outside,mem_sdiff,mem_vertices,mem_Ioo]

theorem cut_cover (link : Link M.pattern.faces l r) (h : U ∈ M.faces) :
    U ⊆ M.tile (M.outside l r) ∨ U ⊆ M.tile (Icc l r) := by
  obtain ⟨A,g,rfl⟩ := M.mem_faces.mp h
  by_cases inside : ∃ i ∈ A, l < i ∧ i < r
  · obtain ⟨i,m,u,v⟩ := inside
    exact .inr (M.tile_mono (fun _ j => mem_Icc.mpr (confines M.pattern.split link g m u v j)))
  exact .inl (M.tile_mono (fun i m => M.outside_mem.mpr
    ⟨mem_vertices.mp (M.pattern.face_bound g m),fun e => inside ⟨i,m,e⟩⟩))

theorem cut_inter (lr : l < r) (rn : r ≤ n) :
    M.tile (M.outside l r) ∩ M.tile (Icc l r) = M.tile {l,r} := by
  rw [M.tile_inter]
  apply congrArg M.tile
  apply Finset.ext; intro i
  simp only [mem_inter,M.outside_mem,mem_Icc,mem_insert,mem_singleton]
  omega

theorem join_cut (link : Link M.pattern.faces l r)
    (treeU : FaceTree M.dev M.faces U) (treeV : FaceTree M.dev M.faces V)
    (u : U ⊆ M.tile (M.outside l r)) (v : V ⊆ M.tile (Icc l r))
    (s : M.tile {l,r} ⊆ U) (t : M.tile {l,r} ⊆ V) :
    FaceTree M.dev M.faces (U ∪ V) := by
  have cover (W) (hw : W ∈ M.faces) := M.cut_cover link hw
  obtain ⟨lr,A,h,lo,hi⟩ := link
  have sub : ({l,r} : Finset ℕ) ⊆ A := by
    intro i m
    rcases mem_insert.mp m with rfl|e
    · exact lo
    rwa [mem_singleton.mp e]
  have cut := M.cut_inter lr (mem_vertices.mp (M.pattern.face_bound h hi))
  have eq : U ∩ V = M.tile {l,r} := by
    apply Set.Subset.antisymm
    · rw [← cut]
      exact Set.inter_subset_inter u v
    exact Set.subset_inter s t
  exact .glue treeU treeV (by rw [eq]; exact M.compact_tile h sub)
    (by rw [eq]; exact M.tile_cell h sub) ⟨_,_,u,v,cut.trans eq.symm,cover⟩

theorem region_sub (h : Splits l r K) : M.region K ⊆ M.tile (Icc l r) := by
  intro z hz
  obtain ⟨A,m,hx⟩ := M.region_mem.mp hz
  exact M.tile_mono (fun _ u => mem_Icc.mpr (h.indices m u)) hx

theorem attach (s : Splits l r K) (link : Link M.pattern.faces l r)
    (old : FaceTree M.dev M.faces U)
    (outsideU : U ⊆ M.tile (M.outside l r)) (side : M.tile {l,r} ⊆ U)
    (child : K.Nonempty → FaceTree M.dev M.faces (M.region K)) :
    FaceTree M.dev M.faces (U ∪ M.region K) := by
  rcases K.eq_empty_or_nonempty with e|g
  · have z : M.region K = ∅ := by ext x; rw [M.region_mem,e]; simp
    rwa [z,Set.union_empty]
  apply M.join_cut link old (child g) outsideU (M.region_sub s) side
  obtain ⟨A,m⟩ := g
  obtain ⟨_,_,_,lo,ij,jk,hi,_⟩ := s.face m
  obtain ⟨B,mB,lB,rB⟩ := s.base (by omega)
  have sub : ({l,r} : Finset ℕ) ⊆ B := by
    intro i h
    rcases mem_insert.mp h with rfl|e
    · exact lB
    rwa [mem_singleton.mp e]
  exact fun _ hx => M.region_mem.mpr ⟨B,mB,M.tile_mono sub hx⟩

theorem region_fork (A : Finset ℕ) (K H : Faces) :
    M.region (insert A (K ∪ H)) = (M.tile A ∪ M.region K) ∪ M.region H := by
  ext z
  simp only [M.region_mem,mem_insert,mem_union,Set.mem_union]
  constructor
  · rintro ⟨B,e,m⟩
    rcases e with rfl|l|r
    · exact .inl (.inl m)
    · exact .inl (.inr ⟨B,l,m⟩)
    exact .inr ⟨B,r,m⟩
  rintro ((h|⟨B,g,m⟩)|⟨B,g,m⟩)
  · exact ⟨A,.inl rfl,h⟩
  · exact ⟨B,.inr (.inl g),m⟩
  exact ⟨B,.inr (.inr g),m⟩

theorem region_tree (s : Splits l r K) (sub : K ⊆ M.pattern.faces)
    (someFace : K.Nonempty) : FaceTree M.dev M.faces (M.region K) := by
  induction s with
  | side => simp at someFace
  | @cut l m r K H lm mr left right ih jh =>
    have top := sub (mem_insert_self _ _)
    have rn := mem_vertices.mp (M.pattern.face_bound top (show r ∈ _ by simp))
    have llink : Link M.pattern.faces l m := ⟨lm,_,top,by simp,by simp⟩
    have rlink : Link M.pattern.faces m r := ⟨mr,_,top,by simp,by simp⟩
    have outsideT (a b : ℕ) (h : a=l ∧ b=m ∨ a=m ∧ b=r) :
        M.tile {l,m,r} ⊆ M.tile (M.outside a b) := by
      apply M.tile_mono
      intro i hi
      rw [M.outside_mem]
      simp only [mem_insert,mem_singleton] at hi
      omega
    have leftTree := M.attach left llink (.face (M.tile_mem top)) (outsideT l m (by omega))
      (M.tile_mono (by intro i h; simp only [mem_insert,mem_singleton] at h ⊢; omega))
      (ih (fun _ h => sub (mem_insert_of_mem (mem_union_left _ h))))
    rw [M.region_fork]
    refine M.attach right rlink leftTree ?_ ?_
      (jh (fun _ h => sub (mem_insert_of_mem (mem_union_right _ h))))
    · apply Set.union_subset (outsideT m r (by omega))
      apply (M.region_sub left).trans
      apply M.tile_mono
      intro i h
      rw [M.outside_mem]
      rw [mem_Icc] at h
      omega
    apply Set.Subset.trans _ Set.subset_union_left
    apply M.tile_mono
    intro i hi
    simp only [mem_insert,mem_singleton] at hi ⊢
    omega

theorem face_tree : FaceTree M.dev M.faces Set.univ := by
  obtain ⟨A,m,_⟩ := M.pattern.split.base M.pattern.size
  rw [← M.region_full]
  exact M.region_tree M.pattern.split (Finset.Subset.refl _) ⟨A,m⟩

end Model

end UltrametricPotentials.Moments.Realize
