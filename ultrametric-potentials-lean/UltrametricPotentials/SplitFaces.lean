import SplitCode
/-! Read local face sets in the original occurrence numbers and prove an exact partition. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j k l m r a b : ℕ} {M : Model n} {H : Pattern n} {p : Config}
  {A B C : Arm (Fin (n+1))} {L R : Faces} {I J : Finset ℕ}

variable {T : Pattern m} {P : Pattern (j-i)} {Q : Pattern (n+1-(j-i))}

/-- Reinsert the local faces into the original numbering. -/
def onArc (n a : ℕ) (K : Faces) : Faces := K.image (fun F => F.image (around n a))

def readPanels (s : Finset (Finset (Fin (n+1)))) : Faces :=
  s.image (fun F => F.image Fin.val)

theorem read_code (c : Code (index n) 0 n H.faces C) :
    readPanels (triangles (outer (index n) n C)) = H.faces := by
  simp only [triangles,outer,panels,union_empty,code_panels c,readPanels,image_image]
  conv_rhs => rw [← Finset.image_id (s:=H.faces)]
  apply Finset.image_congr
  intro F h
  simp only [Function.comp_apply,image_image,id_eq]
  conv_rhs => rw [← Finset.image_id (s:=F)]
  apply Finset.image_congr
  intro k hk
  exact min_eq_left (H.split.indices h hk).2

theorem Piece.panels_read (s : Piece n p a b T A) :
    readPanels (panels A (index n a) (index n b)) = onArc n a T.faces := by
  have h := code_panels s.code
  rw [visit_zero s.start,s.last] at h
  simp only [h,readPanels,onArc,image_image]
  apply Finset.image_congr
  intro F f
  simp only [Function.comp_apply,image_image]
  apply Finset.image_congr
  intro k hk
  exact visit_val s.start ((T.split.indices f hk).2.trans s.smaller.le)

theorem Decomposition.cover (d : Decomposition H p i j P Q) :
    onArc n i P.faces ∪ onArc n j Q.faces = H.faces := by
  obtain ⟨C,A,B,c,r,l,v⟩ := d.cut
  rw [← l.panels_read,← v.panels_read,← read_code c,← r.same]
  simp only [triangles,readPanels,image_union]

theorem arc_corner (h : I ∈ onArc n a T.faces) (mem : k ∈ I) :
    ∃ t ≤ m, around n a t = k := by
  obtain ⟨F,f,rfl⟩ := mem_image.mp h
  obtain ⟨t,g,rfl⟩ := mem_image.mp mem
  exact ⟨t,(T.split.indices f g).2,rfl⟩

theorem arc_limits (ij : i < j) (jn : j ≤ n)
    (h : I ∈ onArc n i P.faces) (mem : k ∈ I) : i ≤ k ∧ k ≤ j := by
  obtain ⟨t,ht,rfl⟩ := arc_corner h mem
  unfold around
  split <;> omega

theorem return_limits (ij : i < j) (jn : j ≤ n)
    (h : I ∈ onArc n j Q.faces) (mem : k ∈ I) : k ≤ i ∨ j ≤ k := by
  obtain ⟨t,ht,rfl⟩ := arc_corner h mem
  unfold around
  split <;> omega

theorem Decomposition.common (d : Decomposition H p i j P Q)
    (l : I ∈ onArc n i P.faces) (r : J ∈ onArc n j Q.faces) :
    I ∩ J ⊆ {i,j} := by
  intro k hk
  obtain ⟨x,y⟩ := mem_inter.mp hk
  have h := arc_limits d.inner.edge.1 d.inner.bound l x
  have g := return_limits d.inner.edge.1 d.inner.bound r y
  simp only [mem_insert,mem_singleton]
  omega

theorem Decomposition.disjoint (d : Decomposition H p i j P Q) :
    Disjoint (onArc n i P.faces) (onArc n j Q.faces) := by
  apply Finset.disjoint_left.mpr
  intro I l r
  have h := d.common l r
  rw [inter_self] at h
  have count := card_le_card h
  have mem : I ∈ H.faces := by rw [← d.cover]; exact mem_union_left _ l
  rw [face_card H.split mem] at count
  simp [d.inner.edge.1.ne] at count

theorem Piece.base (s : Piece n p a b T A) :
    ∃ I ∈ onArc n a T.faces, ({a,b} : Finset ℕ) ⊆ I := by
  obtain ⟨F,h,l,r⟩ := T.split.base T.size
  have stop : around n a m = b := by
    rw [← visit_val s.start s.smaller.le,s.last]
    exact min_eq_left s.stop
  refine ⟨_,mem_image_of_mem _ h,?_⟩
  intro x hx
  rcases mem_insert.mp hx with e|e
  · exact mem_image.mpr ⟨0,l,by simp [around,s.start,e]⟩
  exact mem_image.mpr ⟨m,r,stop.trans (mem_singleton.mp e).symm⟩

theorem Decomposition.incident (d : Decomposition H p i j P Q) :
    (∃ I ∈ onArc n i P.faces, ({i,j} : Finset ℕ) ⊆ I) ∧
    (∃ J ∈ onArc n j Q.faces, ({i,j} : Finset ℕ) ⊆ J) := by
  obtain ⟨_,_,_,_,_,x,y⟩ := d.cut
  exact ⟨x.base,by rw [pair_comm i j]; exact y.base⟩

end UltrametricPotentials.Moments.Flip
