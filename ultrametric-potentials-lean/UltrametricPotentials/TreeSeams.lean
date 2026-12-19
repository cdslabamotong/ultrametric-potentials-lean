import TreeNumbering

/-! Every directed face side is a cut boundary side or a paired interior side.
The closing side of a subtree is handled by its parent. -/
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

def DoneSide (p : Sites n) (b : Table n) (F : Finset (Set (Fin n))) (ι : ℕ → Fin n)
    (K : Faces) (s t : ℕ) : Prop :=
  (s+1 = t ∧ CutSide p b F (ι s) (ι t)) ∨ (Directed K t s ∧ ¬ Eligible p b (ι s) (ι t))

theorem DoneSide.mono (v : DoneSide p b F ι K s t) (sub : K ⊆ H) :
    DoneSide p b F ι H s t :=
  v.imp id (fun h => ⟨h.1.mono sub,h.2⟩)

theorem child_ok (hb : IsBottleneck p b) (c : Code ι l r K P)
    (m : MatchesSide p b F P (ι l) (ι r)) (sub : K ⊆ H) (top : Directed H l r) :
    DoneSide p b F ι H l r ∧ (P ≠ .side → DoneSide p b F ι H r l) := by
  by_cases v : P = .side
  · have h := c.size
    rw [v,Arm.size] at h
    exact ⟨.inl ⟨by omega,m.mp v⟩,fun ne => (ne v).elim⟩
  have no : ¬ Eligible p b (ι l) (ι r) := fun e => v (m.mpr (.inl e))
  exact ⟨.inr ⟨(numbered_base c v).mono sub,no⟩,
    fun _ => .inr ⟨top,fun e => no (e.reverse hb)⟩⟩

theorem nonempty_arm (c : Code ι l r K P) (m : I ∈ K) : P ≠ .side := by
  cases c <;> simp_all

theorem classify (hb : IsBottleneck p b) (c : Code ι l r K P)
    (q : Stitched p b F P (ι l) (ι r)) (e : Directed K s t) :
    (s = r ∧ t = l) ∨ DoneSide p b F ι K s t := by
  induction c with
  | side => obtain ⟨_,u,_⟩ := e; simp at u
  | @cut l m r K H A B lm mr L R ih ig =>
    let W := insert ({l,m,r} : Finset ℕ) (K ∪ H)
    have subL : K ⊆ W := fun _ v => mem_insert_of_mem (mem_union_left _ v)
    have subR : H ⊆ W := fun _ v => mem_insert_of_mem (mem_union_right _ v)
    have topL : Directed W l m :=
      ⟨_,mem_insert_self _ _,l,m,r,lm,mr,rfl,.inl ⟨rfl,rfl⟩⟩
    have topR : Directed W m r :=
      ⟨_,mem_insert_self _ _,l,m,r,lm,mr,rfl,.inr (.inl ⟨rfl,rfl⟩)⟩
    rw [Stitched] at q
    obtain ⟨fl,sl,fr,sr⟩ := q
    obtain ⟨cl,rl⟩ := child_ok hb L fl subL topL
    obtain ⟨cr,rr⟩ := child_ok hb R fr subR topR
    obtain ⟨I,u,v⟩ := e
    rcases mem_insert.mp u with rfl|w
    · rcases v.root lm mr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|h
      · exact .inr cl
      · exact .inr cr
      exact .inl h
    right
    rcases mem_union.mp w with f|f
    · rcases ih sl ⟨I,f,v⟩ with ⟨rfl,rfl⟩|h
      · exact rl (nonempty_arm L f)
      exact h.mono subL
    rcases ig sr ⟨I,f,v⟩ with ⟨rfl,rfl⟩|h
    · exact rr (nonempty_arm R f)
    exact h.mono subR

theorem Sheet.classify (h : Sheet p b U T ι) (hb : IsBottleneck p b)
    (e : Directed T.faces s t) :
    (RimSide N s t ∧ CutSide p b F (ι s) (ι t)) ∨
      (Directed T.faces t s ∧ ¬ Eligible p b (ι s) (ι t)) := by
  obtain ⟨P,c,q⟩ := h.numbering
  rcases Assembly.classify hb c q e with ⟨rfl,rfl⟩|⟨d,u⟩|z
  · exact .inl ⟨.inr ⟨rfl,rfl⟩,h.closing⟩
  · obtain ⟨I,m,v⟩ := e
    exact .inl ⟨.inl ⟨d,(T.split.indices m v.ends.2.1).2⟩,u⟩
  exact .inr z

end UltrametricPotentials.Assembly
