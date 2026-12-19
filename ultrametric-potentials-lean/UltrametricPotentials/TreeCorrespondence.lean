import TreeSeams

/-! Exact correspondence of faces, sides, and adjacencies. -/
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

theorem Sheet.face (h : Sheet p b U T ι) (m : I ∈ T.faces) :
    ∃! A, A ∈ U ∧ I.image ι = sites A := by
  have v : I.image ι ∈ U.image sites := by
    rw [← h.panels_eq]
    exact mem_image_of_mem _ m
  obtain ⟨A,a,d⟩ := mem_image.mp v
  exact ⟨A,⟨a,d.symm⟩,fun _ w => sites_injective F (w.2.symm.trans d.symm)⟩

theorem Sheet.occurrence (h : Sheet p b U T ι) (m : A ∈ U) :
    ∃! I, I ∈ T.faces ∧ I.image ι = sites A := by
  have v : sites A ∈ T.faces.image (fun I => I.image ι) := by
    rw [h.panels_eq]
    exact mem_image_of_mem _ m
  obtain ⟨I,a,d⟩ := mem_image.mp v
  exact ⟨I,⟨a,d⟩,fun _ w => h.unique w.1 a (w.2.trans d.symm)⟩

theorem labels (lab : ({l,m,r} : Finset ℕ).image ι = sites A) :
    A.val = {ι l,ι m,ι r} := by
  apply Set.toFinset_inj.mp
  unfold sites at lab
  rw [← lab]
  simp

theorem Sheet.left (h : Sheet p b U T ι) (a : I ∈ T.faces)
    (lab : I.image ι = sites A) (e : Port I s t) : OnLeft p A.val (ι s) (ι t) := by
  obtain ⟨x,y,z,d,f,rfl,w⟩ := e
  have pos := h.positive x y z d f a
  rw [labels lab]
  apply Turn.left (x:=ι x) (y:=ι y) (z:=ι z) _ pos
  rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Turn]

theorem Sheet.lift_side (h : Sheet p b U T ι) (u : Triangulates p F)
    (m : A ∈ U) (v : OnLeft p A.val i j) :
    ∃ I s t, I ∈ T.faces ∧ I.image ι = sites A ∧ Port I s t ∧ ι s = i ∧ ι t = j := by
  obtain ⟨I,⟨a,lab⟩,_⟩ := h.occurrence m
  obtain ⟨x,y,z,_,d,f,_,rfl⟩ := T.split.face a
  have face : LeftFace p F (ι x) (ι y) (ι z) :=
    ⟨h.positive x y z d f a,by rw [← labels lab]; exact A.property⟩
  rcases (turn_iff u v face).mpr (labels lab).symm with e|e|e
  · exact ⟨_,x,y,a,lab,⟨x,y,z,d,f,rfl,.inl ⟨rfl,rfl⟩⟩,e⟩
  · exact ⟨_,y,z,a,lab,⟨x,y,z,d,f,rfl,.inr (.inl ⟨rfl,rfl⟩)⟩,e⟩
  exact ⟨_,z,x,a,lab,⟨x,y,z,d,f,rfl,.inr (.inr ⟨rfl,rfl⟩)⟩,e⟩

theorem Sheet.rim_iff (h : Sheet p b U T ι) (hb : IsBottleneck p b)
    (d : Directed T.faces s t) : RimSide N s t ↔ CutSide p b F (ι s) (ι t) := by
  rcases h.classify hb d with ⟨v,e⟩|⟨v,e⟩
  · exact iff_of_true v e
  refine iff_of_false (no_reverse_rim v) ?_
  obtain ⟨I,a,w⟩ := v
  obtain ⟨A,⟨_,lab⟩,_⟩ := h.face a
  exact fun cut => cut.elim e (fun r => r A (h.left a lab w))

theorem Sheet.glue (h : Sheet p b U T ι) (hb : IsBottleneck p b)
    (u : Triangulates p F) (m : A ∈ U) (e : Across p b A i j B) :
    ∃ I J s t, I ∈ T.faces ∧ J ∈ T.faces ∧ I.image ι = sites A ∧ J.image ι = sites B ∧
      Port I s t ∧ Port J t s ∧ ι s = i ∧ ι t = j := by
  obtain ⟨I,s,t,a,lab,v,rfl,rfl⟩ := h.lift_side u m e.1
  rcases h.classify hb ⟨I,a,v⟩ with ⟨_,c⟩|⟨⟨J,d,w⟩,_⟩
  · exact (e.sewn c).elim
  obtain ⟨C,⟨_,lab'⟩,_⟩ := h.face d
  have eq : C = B := Subtype.ext ((h.left d lab' w).unique e.2.1 u C.property B.property)
  subst C
  exact ⟨I,J,s,t,a,d,lab,lab',v,w,rfl,rfl⟩

theorem Sheet.pair (h : Sheet p b U T ι) (hb : IsBottleneck p b)
    (a : I ∈ T.faces) (d : J ∈ T.faces) (la : I.image ι = sites A) (lb : J.image ι = sites B)
    (v : Port I s t) (w : Port J t s) : Across p b A (ι s) (ι t) B := by
  rcases h.classify hb ⟨I,a,v⟩ with ⟨r,_⟩|⟨_,e⟩
  · exact (no_reverse_rim (T:=T) ⟨J,d,w⟩ r).elim
  exact ⟨h.left a la v,h.left d lb w,e,fun x => e (x.reverse hb)⟩

theorem Sheet.adj_iff (h : Sheet p b U T ι) (hb : IsBottleneck p b)
    (u : Triangulates p F) (a : I ∈ T.faces) (d : J ∈ T.faces)
    (la : I.image ι = sites A) (lb : J.image ι = sites B) :
    (retained p b F).Adj A B ↔ ∃ s t, Port I s t ∧ Port J t s := by
  constructor
  · rintro ⟨i,j,e⟩
    obtain ⟨C,⟨m,lc⟩,_⟩ := h.face a
    have eq := sites_injective F (lc.symm.trans la)
    subst C
    obtain ⟨X,Y,s,t,f,g,lx,ly,v,w,_,_⟩ := h.glue hb u m (show Across p b A i j B from e)
    have x : X = I := h.unique f a (lx.trans la.symm)
    have y : Y = J := h.unique g d (ly.trans lb.symm)
    subst X Y
    exact ⟨s,t,v,w⟩
  rintro ⟨s,t,v,w⟩
  exact (h.pair hb a d la lb v w).adj

end UltrametricPotentials.Assembly
