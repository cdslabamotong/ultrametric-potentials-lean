import FlipDescent
/-! Moving the distinguished cut without replacing a diagonal.
Faces here are sets of *symbols*, independent of the placement. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {α : Type} {a b c d x y z : α} {A B C L R : Arm α}
  {S T U : Disk α} {p : α → Plane} {i j : Plane}

inductive Recut : Disk α → Disk α → Prop
  | stay (S) : Recut S S
  | swap (S) : Recut S S.swap
  | turn (a b c : α) (A B C : Arm α) : Recut (focus a b c A B C) (focus b c a B C A)
  | trans {S T U} : Recut S T → Recut T U → Recut S U

theorem Recut.steps (r : Recut S T) (i j : Plane) (p : α → Plane) : Steps i j p S T := by
  induction r with
  | stay => exact .stay _
  | swap => exact .swap _
  | turn => exact .turn ..
  | trans _ _ h g => exact h.trans g

theorem Recut.cost (r : Recut S T) (w : Plane → ℝ) (p : α → Plane) :
    phi w p T = phi w p S := by
  induction r with
  | stay => rfl
  | swap => exact phi_swap _ _ _
  | turn => exact phi_turn _ _ _ _ _ _ _ _
  | trans _ _ h g => exact g.trans h

theorem Recut.pos (r : Recut S T) (h : Positive p S) : Positive p T :=
  (r.steps (0,0) (0,0) p).positive h

theorem Recut.simple (r : Recut S T) (nd : S.rim.Nodup) : T.rim.Nodup :=
  (r.steps (0,0) (0,0) (fun _ => (0,0))).rim.perm.nodup_iff.mp nd

def Center (S : Disk α) (a b c : α) : Prop := ∃ A B C, Recut S (focus a b c A B C)

theorem Center.turn (h : Center S a b c) : Center S b c a := by
  obtain ⟨A,B,C,r⟩ := h
  exact ⟨B,C,A,r.trans (.turn ..)⟩

theorem Center.pos (h : Center S a b c) (good : Positive p S) :
    0 < area (p a) (p b) (p c) := by
  obtain ⟨A,B,C,r⟩ := h
  exact (positive_focus.mp (r.pos good)).1

variable [DecidableEq α] {I : Finset α}

def panels : Arm α → α → α → Finset (Finset α)
  | .side,_,_ => ∅
  | .fork L c R,a,b => insert {a,c,b} (panels L a c ∪ panels R c b)

def triangles (S : Disk α) := panels S.left S.a S.b ∪ panels S.right S.b S.a

theorem triangles_focus (a b c : α) (A B C : Arm α) :
    triangles (focus a b c A B C) =
      insert {a,b,c} (panels A a b ∪ (panels B b c ∪ panels C c a)) := by
  simp only [triangles,focus,panels,union_insert]
  rw [pair_comm c a,Finset.insert_comm b a]

theorem Recut.same (r : Recut S T) : triangles T = triangles S := by
  induction r with
  | stay => rfl
  | swap => exact union_comm _ _
  | @turn a b c A B C =>
    rw [triangles_focus,triangles_focus,pair_comm c a,Finset.insert_comm b a,
      ← union_assoc,union_comm _ (panels A a b)]
  | trans _ _ l r => exact r.trans l

theorem panel_center (r : Recut S ⟨a,b,A,B⟩) (m : I ∈ panels B b a) :
    ∃ x y z, Center S x y z ∧ I = {x,y,z} := by
  induction B generalizing a b A with
  | side => simp [panels] at m
  | fork L c R ih ig =>
    change Recut S (focus a b c A L R) at r
    have u := r.trans (.turn ..)
    have v := u.trans (.turn ..)
    rw [panels,mem_insert,mem_union] at m
    rcases m with e|l|g
    · exact ⟨b,c,a,⟨_,_,_,u⟩,e⟩
    · exact ih (u.trans (.swap _)) l
    exact ig (v.trans (.swap _)) g

theorem center_face (m : ({a,b,c} : Finset α) ∈ triangles S) (good : Positive p S)
    (pos : 0 < area (p a) (p b) (p c)) : Center S a b c := by
  have ex : ∃ x y z, Center S x y z ∧ ({a,b,c} : Finset α) = {x,y,z} := by
    rcases mem_union.mp m with l|r
    · exact panel_center (Recut.swap S) l
    exact panel_center (Recut.stay S) r
  obtain ⟨x,y,z,h,e⟩ := ex
  have ab : a ≠ b := by rintro rfl; simp at pos
  have ac : a ≠ c := by rintro rfl; simp at pos
  have bc : b ≠ c := by rintro rfl; simp at pos
  have ma : a ∈ ({x,y,z} : Finset α) := by rw [← e]; simp
  have mb : b ∈ ({x,y,z} : Finset α) := by rw [← e]; simp
  have mc : c ∈ ({x,y,z} : Finset α) := by rw [← e]; simp
  simp only [mem_insert,mem_singleton] at ma mb mc
  have cases : (x=a ∧ y=b ∧ z=c) ∨ (x=b ∧ y=c ∧ z=a) ∨ (x=c ∧ y=a ∧ z=b) ∨
      (x=b ∧ y=a ∧ z=c) ∨ (x=c ∧ y=b ∧ z=a) ∨ (x=a ∧ y=c ∧ z=b) := by
    rcases ma with h|h|h <;> rcases mb with u|u|u <;> rcases mc with v|v|v <;>
      first | solve | subst x y z; simp
            | exact False.elim (ab (h.trans u.symm))
            | exact False.elim (ac (h.trans v.symm))
            | exact False.elim (bc (u.trans v.symm))
  have no (r : Center S a c b) : False := by
    have t := r.pos good
    rw [flipRight] at t
    linarith only [t,pos]
  rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact h
  · exact h.turn.turn
  · exact h.turn
  · exact (no h.turn).elim
  · exact (no h.turn.turn).elim
  exact (no h).elim

end UltrametricPotentials.Moments.Flip

