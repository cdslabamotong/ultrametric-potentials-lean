import TreeGeometry

/-! A corner shared by several triangles has no hidden identification.
It can be followed from one triangle to the next along paired sides
through that very corner. -/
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
open Relation

def CornerStep (K : Faces) (a d : Finset ℕ × ℕ) : Prop :=
  a.1 ∈ K ∧ d.1 ∈ K ∧ ∃ x y, Port a.1 x y ∧ Port d.1 y x ∧
    ((a.2 = x ∧ d.2 = x) ∨ (a.2 = y ∧ d.2 = y))

theorem fixed_index {a d : Finset ℕ × ℕ} (e : EqvGen (CornerStep K) a d) : a.2 = d.2 := by
  induction e with
  | rel _ _ w =>
    obtain ⟨_,_,_,_,_,_,z⟩ := w
    exact z.elim (fun h => h.1.trans h.2.symm) (fun h => h.1.trans h.2.symm)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ig => exact ih.trans ig

def Fan (H K : Faces) (s : ℕ) : Prop :=
  ∀ I ∈ K, s ∈ I → ∀ J ∈ K, s ∈ J → EqvGen (CornerStep H) (I,s) (J,s)

theorem follow_base (c : Code ι l r K P) (sub : K ⊆ H) (v : Fan H K s)
    (a : I ∈ K) (d : s ∈ I) (b : J ∈ H) (e : Port J l r) (endpt : s = l ∨ s = r) :
    EqvGen (CornerStep H) (I,s) (J,s) := by
  obtain ⟨X,m,w⟩ := numbered_base c (nonempty_arm c a)
  have y : s ∈ X := endpt.elim (fun eq => eq.symm ▸ w.ends.2.1)
    (fun eq => eq.symm ▸ w.ends.1)
  refine .trans _ _ _ (v I a d X m y) (.rel _ _ ⟨sub m,b,r,l,w,e,?_⟩)
  exact endpt.elim (fun z => .inr ⟨z,z⟩) (fun z => .inl ⟨z,z⟩)

theorem corner_fan (c : Code ι l r K P) (sub : K ⊆ H) (s : ℕ) : Fan H K s := by
  induction c with
  | side => intro I m; simp at m
  | @cut l m r K L A B lm mr left right ih ig =>
    let X : Finset ℕ := {l,m,r}
    let W : Faces := insert X (K ∪ L)
    have a : X ∈ H := sub (mem_insert_self _ _)
    have u : K ⊆ H := fun _ b => sub (mem_insert_of_mem (mem_union_left _ b))
    have v : L ⊆ H := fun _ b => sub (mem_insert_of_mem (mem_union_right _ b))
    have pl : Port X l m := ⟨l,m,r,lm,mr,rfl,.inl ⟨rfl,rfl⟩⟩
    have pr : Port X m r := ⟨l,m,r,lm,mr,rfl,.inr (.inl ⟨rfl,rfl⟩)⟩
    by_cases rim : s ∈ X
    · have reach (I : Finset ℕ) (b : I ∈ W) (d : s ∈ I) :
          EqvGen (CornerStep H) (I,s) (X,s) := by
        rcases mem_insert.mp b with h|h
        · rw [h]; exact .refl _
        simp only [X,mem_insert,mem_singleton] at rim
        rcases mem_union.mp h with q|q
        · have := left.split.indices q d
          exact follow_base left u (ih u) q d a pl (by omega)
        have := right.split.indices q d
        exact follow_base right v (ig v) q d a pr (by omega)
      exact fun I b d J f g => .trans _ _ _ (reach I b d) (.symm _ _ (reach J f g))
    have locate (I : Finset ℕ) (a : I ∈ W) (d : s ∈ I) :
        (I ∈ K ∧ s < m) ∨ (I ∈ L ∧ m < s) := by
      rcases mem_insert.mp a with h|h
      · exact (rim (h ▸ d)).elim
      simp only [X,mem_insert,mem_singleton] at rim
      rcases mem_union.mp h with q|q
      · have := left.split.indices q d
        exact .inl ⟨q,by omega⟩
      have := right.split.indices q d
      exact .inr ⟨q,by omega⟩
    intro I b d J f g
    rcases locate I b d with ⟨x,_⟩|⟨x,_⟩ <;> rcases locate J f g with ⟨y,_⟩|⟨y,_⟩
    · exact ih u I x d J y g
    · omega
    · omega
    exact ig v I x d J y g

theorem Sheet.corner_iff (h : Sheet p b U T ι) (a : I ∈ T.faces) (d : J ∈ T.faces)
    (v : s ∈ I) (w : t ∈ J) :
    EqvGen (CornerStep T.faces) (I,s) (J,t) ↔ s = t := by
  refine ⟨fun e => fixed_index e,?_⟩
  rintro rfl
  obtain ⟨P,c,_⟩ := h.numbering
  exact corner_fan c (Subset.refl _) s I a v J d w

theorem Sheet.mark_iff (h : Sheet p b U T ι) (a : I ∈ T.faces) (d : J ∈ T.faces)
    (v : s ∈ I) (w : t ∈ J) :
    h.model.mark s = h.model.mark t ↔ EqvGen (CornerStep T.faces) (I,s) (J,t) := by
  rw [h.corner_iff a d v w]
  exact ⟨h.model.distinct (T.split.indices a v).2 (T.split.indices d w).2,
    congrArg h.model.mark⟩


theorem rim_directed (T : Pattern N) (d : RimSide N s t) : Directed T.faces s t := by
  have size := T.size
  have e : ∃ I ∈ T.faces, s ∈ I ∧ t ∈ I := by
    rcases d with ⟨h,u⟩|⟨rfl,rfl⟩
    · subst t
      exact T.split.chain size (Nat.zero_le _) u
    obtain ⟨I,a,x,y⟩ := T.split.base size
    exact ⟨I,a,y,x⟩
  obtain ⟨I,a,x,y⟩ := e
  obtain ⟨l,m,r,_,lm,mr,_,rfl⟩ := T.split.face a
  have bound := (T.split.indices a (show r ∈ ({l,m,r} : Finset ℕ) by simp)).2
  simp only [mem_insert,mem_singleton] at x y
  refine ⟨_,a,l,m,r,lm,mr,rfl,?_⟩
  unfold RimSide at d
  omega

theorem Sheet.side_unique (h : Sheet p b U T ι) (u : Triangulates p F)
    (a : I ∈ T.faces) (d : J ∈ T.faces) (v : Port I s t) (w : Port J s t) : I = J := by
  obtain ⟨A,⟨_,la⟩,_⟩ := h.face a
  obtain ⟨B,⟨_,lb⟩,_⟩ := h.face d
  have eq : A = B := Subtype.ext ((h.left a la v).unique (h.left d lb w) u A.property B.property)
  subst B
  exact h.unique a d (la.trans lb.symm)

theorem Sheet.rim_once (h : Sheet p b U T ι) (u : Triangulates p F) (d : RimSide N s t) :
    ∃! I, I ∈ T.faces ∧ Port I s t := by
  obtain ⟨I,a,v⟩ := rim_directed T d
  exact ⟨I,⟨a,v⟩,fun _ z => h.side_unique u z.1 a z.2 v⟩

end UltrametricPotentials.Assembly
