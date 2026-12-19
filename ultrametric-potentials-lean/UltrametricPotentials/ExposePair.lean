import FaceRecut
/-! With distinct boundary symbols, a face of an arm containing both
ends of the base must be the root triangle of that arm. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {α : Type} {a b c d x y z : α} {A B C L R : Arm α}
  {S T U : Disk α} {p : α → Plane} {i j : Plane}

variable [DecidableEq α] {I : Finset α}

theorem panel_symbol (m : I ∈ panels A a b) (h : x ∈ I) :
    x = a ∨ x = b ∨ x ∈ A.inside := by
  induction A generalizing a b with
  | side => simp [panels] at m
  | fork L c R l r =>
    rw [panels,mem_insert,mem_union] at m
    simp only [Arm.inside,List.mem_append,List.mem_cons]
    rcases m with e|v|v
    · rw [e,mem_insert,mem_insert,mem_singleton] at h
      tauto
    · have w := l v
      tauto
    have w := r v
    tauto

theorem panel_at_base (nd : (Disk.mk a b A B).rim.Nodup) (m : I ∈ panels A a b)
    (l : a ∈ I) (r : b ∈ I) : ∃ L c R, A = .fork L c R ∧ I = {a,c,b} := by
  have split := List.nodup_append.mp nd
  have out := (List.nodup_cons.mp split.1).1
  have away : b ∉ a :: A.inside := fun h =>
    List.disjoint_left.mp split.2.2 h (List.mem_cons_self ..)
  cases A with
  | side => simp [panels] at m
  | fork L c R =>
    simp only [List.mem_cons,Arm.inside,List.mem_append,not_or] at out away
    rw [panels,mem_insert,mem_union] at m
    rcases m with e|v|v
    · exact ⟨L,c,R,rfl,e⟩
    · rcases panel_symbol v r with z|z|z
      · exact (away.1 z).elim
      · exact (away.2.2.1 z).elim
      exact (away.2.1 z).elim
    rcases panel_symbol v l with z|z|z
    · exact (out.2.1 z).elim
    · exact (away.1 z.symm).elim
    exact (out.2.2 z).elim

/-- Both prescribed triangles are now the two root faces. The route
uses only changes of cut and does not permute the placement. -/
theorem expose_pair (nd : S.rim.Nodup) (good : Positive p S)
    (m : ({a,b,c} : Finset α) ∈ triangles S) (k : ({a,d,b} : Finset α) ∈ triangles S)
    (pos : PairPos (p a) (p b) (p c) (p d)) :
    ∃ L R B C, Recut S (focus a b c (.fork L d R) B C) := by
  obtain ⟨A,B,C,q⟩ := center_face m good pos.abc
  have simple := q.simple nd
  rw [← q.same] at k
  have da : d ≠ a := by
    rintro rfl
    have h := pos.adb
    simp at h
  have db : d ≠ b := by
    rintro rfl
    have h := pos.adb
    simp at h
  have dc : d ≠ c := by
    rintro rfl
    have h := pos.adb
    rw [flipRight] at h
    linarith only [pos.abc,h]
  rcases mem_union.mp k with left|right
  · obtain ⟨L,x,R,rfl,e⟩ := panel_at_base simple left (by simp) (by simp)
    have v : d ∈ ({a,x,b} : Finset α) := by rw [← e]; simp
    simp only [mem_insert,mem_singleton] at v
    have dx : d = x := (v.resolve_left da).resolve_right db
    subst x
    exact ⟨_,_,_,_,q⟩
  have rev := (Recut.swap _).simple simple
  obtain ⟨L,x,R,eq,e⟩ := panel_at_base (a:=b) (b:=a) rev right (by simp) (by simp)
  change Arm.fork B c C = Arm.fork L x R at eq
  have cx := (Arm.fork.inj eq).2.1
  have v : d ∈ ({b,x,a} : Finset α) := by rw [← e]; simp
  simp only [mem_insert,mem_singleton] at v
  exact (dc (((v.resolve_left db).resolve_right da).trans cx.symm)).elim

variable {n l r : ℕ} {ι : ℕ → α} {K : Faces}

theorem code_panels (h : Code ι l r K A) :
    panels A (ι l) (ι r) = K.image (fun F => F.image ι) := by
  induction h with
  | side => simp [panels]
  | cut _ _ _ _ h g => simp only [panels,h,g,image_insert,image_union,image_singleton]

omit [DecidableEq α] in
theorem code_positive (h : Code ι l r K A) (pos : StrictFaces K (p ∘ ι)) :
    All (fun i j k => 0 < area (p i) (p j) (p k)) A (ι l) (ι r) := by
  induction h with
  | side => trivial
  | @cut l m r K H A B lm mr _ _ x y =>
    exact ⟨pos l m r lm mr (by simp),
      x (fun i j k u v w => pos i j k u v (mem_insert_of_mem (mem_union_left _ w))),
      y (fun i j k u v w => pos i j k u v (mem_insert_of_mem (mem_union_right _ w)))⟩

omit [DecidableEq α] in
theorem code_rim (h : Code ι 0 n K A) :
    (outer ι n A).rim = Reduce.sequence ι 0 (n+1) := by
  have eq := h.size
  rw [show n+1 = A.size+1+1 by omega]
  simp only [outer,Disk.rim,Arm.inside,inside_code h,List.cons_append,List.nil_append]
  unfold Reduce.sequence
  rw [List.range'_succ,List.range'_concat]
  simp [show 1 + A.size = n by omega]

omit [DecidableEq α] in
theorem code_simple (h : Code ι 0 n K A)
    (inj : ∀ x ≤ n, ∀ y ≤ n, ι x = ι y → x = y) :
    (outer ι n A).rim.Nodup := by
  rw [code_rim h,Reduce.sequence]
  apply List.Nodup.map_on _ (List.nodup_range' ..)
  intro x hx y hy e
  simp only [List.mem_range',one_mul,zero_add] at hx hy
  exact inj x (by omega) y (by omega) e

theorem code_face (h : Code ι 0 n K A) {a b c : ℕ} (m : ({a,b,c} : Finset ℕ) ∈ K) :
    ({ι a,ι b,ι c} : Finset α) ∈ triangles (outer ι n A) := by
  apply mem_union_left
  change _ ∈ panels A (ι 0) (ι n)
  rw [code_panels h]
  exact mem_image.mpr ⟨_,m,by simp⟩

end UltrametricPotentials.Moments.Flip

