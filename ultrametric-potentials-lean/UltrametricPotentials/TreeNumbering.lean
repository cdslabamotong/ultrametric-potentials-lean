import TreeArms
import DiskInduction

/-! Numbered occurrences. Each fork contributes the index strictly
between the two child intervals. Its label need not be a new site. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Assembly
open Delaunay Dual Finset
open scoped Classical
variable {n : ℕ} {p : Sites n} {b : Table n} {F : Finset (Set (Fin n))}
  {A B C X Y : Face F} {i j k x y : Fin n} {U W Z : Finset (Face F)}
open Moments.Reduce Moments.Flip Moments.Collapse Moments.Present
variable {L R P : Arm (Fin n)}
variable {ι : ℕ → Fin n} {l m r s t N : ℕ} {K H : Faces} {I J : Finset ℕ} {T : Pattern N}

/-- A counterclockwise side of a numbered face. -/
def Port (I : Finset ℕ) (s t : ℕ) : Prop :=
  ∃ x y z : ℕ, x < y ∧ y < z ∧ I = {x,y,z} ∧
    ((s = x ∧ t = y) ∨ (s = y ∧ t = z) ∨ (s = z ∧ t = x))

def Directed (K : Faces) (s t : ℕ) : Prop := ∃ I ∈ K, Port I s t

theorem Port.ends (v : Port I s t) : s ∈ I ∧ t ∈ I ∧ s ≠ t := by
  obtain ⟨x,y,z,a,d,rfl,e⟩ := v
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp <;> omega

theorem Port.root (v : Port {l,m,r} s t) (lm : l < m) (mr : m < r) :
    (s = l ∧ t = m) ∨ (s = m ∧ t = r) ∨ (s = r ∧ t = l) := by
  obtain ⟨x,y,z,a,d,e,g⟩ := v
  obtain ⟨rfl,rfl,rfl⟩ := sorted_eq lm mr a d e.symm
  exact g

theorem Directed.mono (v : Directed K s t) (sub : K ⊆ H) : Directed H s t := by
  obtain ⟨I,m,e⟩ := v
  exact ⟨I,sub m,e⟩

theorem no_reverse_rim (u : Directed T.faces t s) (d : RimSide N s t) : False := by
  obtain ⟨I,m,x,y,z,a,c,rfl,e⟩ := u
  have bound := (T.split.indices m (show z ∈ ({x,y,z} : Finset ℕ) by simp)).2
  unfold RimSide at d
  omega

theorem numbered_base (h : Code ι l r K P) (v : P ≠ .side) : Directed K r l := by
  cases h with
  | side => exact (v rfl).elim
  | @cut _ m _ _ _ _ _ d e _ _ =>
    exact ⟨_,mem_insert_self _ _,l,m,r,d,e,rfl,.inr (.inr ⟨rfl,rfl⟩)⟩

theorem numbered_size (h : Code ι l r K P) : K.card = P.size := by
  induction h with
  | side => simp [Arm.size]
  | @cut a m c L R A B am mc left right ih ig =>
    have no : ({a,m,c} : Finset ℕ) ∉ L ∪ R := by
      intro v
      rcases mem_union.mp v with u|u
      · have := left.split.indices u (show c ∈ ({a,m,c} : Finset ℕ) by simp)
        omega
      have := right.split.indices u (show a ∈ ({a,m,c} : Finset ℕ) by simp)
      omega
    have dis : Disjoint L R := by
      apply Finset.disjoint_left.mpr
      intro I u v
      obtain ⟨x,y,z,_,d,e,w,rfl⟩ := left.split.face u
      have := right.split.indices v (show x ∈ ({x,y,z} : Finset ℕ) by simp)
      omega
    rw [card_insert_of_not_mem no,card_union_of_disjoint dis,ih,ig,Arm.size]

/-- Morphisms to a numbered disk may repeat site labels. Each face
still occurs exactly once with its own ordered corner indices. -/
structure Sheet (p : Sites n) (b : Table n) (U : Finset (Face F))
    (T : Pattern N) (ι : ℕ → Fin n) : Prop where
  size : N = U.card + 1
  positive : StrictFaces T.faces (p ∘ ι)
  numbering : ∃ P, Code ι 0 N T.faces P ∧ Stitched p b F P (ι 0) (ι N)
  closing : CutSide p b F (ι N) (ι 0)
  panels_eq : T.faces.image (fun I => I.image ι) = U.image sites
  unique : Set.InjOn (fun I : Finset ℕ => I.image ι) ↑T.faces

theorem number (d : Built p b U P i j) (m : U.Nonempty)
    (q : CutSide p b F j i) :
    ∃ (N : ℕ) (T : Pattern N) (ι : ℕ → Fin n), Sheet p b U T ι := by
  obtain ⟨ι,K,h,a,c⟩ := arm_numbering i j P
  have pos := Finset.card_pos.mpr m
  have count := d.count
  have faces : K.image (fun I => I.image ι) = U.image sites := by
    rw [← code_panels h,a,c,d.faces]
  refine ⟨P.size+1,⟨K,by omega,h.split⟩,ι,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · exact congrArg (· + 1) count
  · exact h.strict (by rw [a,c]; exact d.positive)
  · exact ⟨P,h,by rw [a,c]; exact d.seams⟩
  · rw [a,c]
    exact q
  · exact faces
  apply card_image_iff.mp
  change (K.image (fun I => I.image ι)).card = K.card
  rw [faces,card_image_of_injective _ (sites_injective F),numbered_size h,count]

end UltrametricPotentials.Assembly
