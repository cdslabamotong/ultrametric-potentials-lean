import VisibleFlip
/-! Reopen a reachable disk along the original closing side.
This recovers the original linear order of the symbols. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {α : Type} {a b c d x y z : α} {A B C L R : Arm α}
  {S T U : Disk α} {p : α → Plane} {i j : Plane}

theorem end_of_side (h : x = b ∨ x ∈ A.inside) :
    ∃ y C, Recut ⟨a,b,A,B⟩ ⟨x,y,C,.side⟩ := by
  induction A generalizing a b B with
  | side =>
    have xb : x = b := by simpa [Arm.inside] using h
    subst b
    exact ⟨_,_,.swap _⟩
  | fork L c R left right =>
    have v : Recut ⟨a,b,.fork L c R,B⟩ (focus b a c B L R) := .swap _
    have u := v.trans (.turn ..)
    simp only [Arm.inside,List.mem_append,List.mem_cons] at h
    by_cases m : x = c ∨ x ∈ L.inside
    · obtain ⟨y,D,q⟩ := left (a:=a) (B:=.fork R b B) m
      exact ⟨y,D,u.trans q⟩
    obtain ⟨y,D,q⟩ := right (a:=c) (b:=b) (B:=.fork B a L) (by tauto)
    exact ⟨y,D,(u.trans (.turn ..)).trans q⟩

theorem restore_start (m : x ∈ S.rim) : ∃ y C, Recut S ⟨x,y,C,.side⟩ := by
  obtain ⟨a,b,A,B⟩ := S
  simp only [Disk.rim,List.mem_append,List.mem_cons] at m
  by_cases h : x = b ∨ x ∈ A.inside
  · exact end_of_side h
  obtain ⟨y,D,q⟩ := end_of_side (a:=b) (b:=a) (A:=B) (B:=A) (x:=x) (by tauto)
  exact ⟨y,D,(Recut.swap _).trans q⟩

theorem same_start {l r : List α} (nd : (x :: l).Nodup)
    (rot : List.IsRotated (x :: l) (x :: r)) : l = r := by
  obtain ⟨k,hk,e⟩ := List.isRotated_iff_mod.mp rot
  rcases hk.eq_or_lt with eq|lt
  · rw [eq,List.rotate_length] at e
    exact (List.cons.inj e).2
  have v := congrArg List.head? e
  rw [List.head?_rotate lt,List.getElem?_eq_getElem lt,List.head?_cons,Option.some.injEq] at v
  have eq : k = 0 := nd.getElem_inj_iff.mp
    (show (x :: l)[k] = (x :: l)[0] from v)
  rw [eq,List.rotate_zero] at e
  exact (List.cons.inj e).2

variable {n : ℕ} {K : Pattern n} {ι : ℕ → α}

/-- The numbering on a reachable disk is recovered exactly, with the
same closing side and the same initial vertex. -/
theorem restore_code (code : Code ι 0 n K.faces A)
    (inj : ∀ x ≤ n, ∀ y ≤ n, ι x = ι y → x = y)
    (r : Steps i j p (outer ι n A) T) :
    ∃ (H : Pattern n) (D : Arm α), Code ι 0 n H.faces D ∧ Recut T (outer ι n D) := by
  have mem : ι 0 ∈ T.rim := r.rim.mem_iff.mp (by simp [outer,Disk.rim])
  obtain ⟨y,D,q⟩ := restore_start mem
  have steps := r.trans (q.steps _ _ _)
  have nd := code_simple code inj
  have rot := steps.rim
  simp only [outer,Disk.rim,Arm.inside,List.cons_append] at nd rot
  have eq := same_start nd rot
  have size : D.size = A.size := by
    simpa [outer,Disk.size,Arm.size] using steps.size
  obtain ⟨inside,last⟩ := List.append_inj eq (by rw [inside_length,inside_length,size])
  have ey := (List.cons.inj last).1
  subst y
  rw [inside_code code,← size] at inside
  obtain ⟨F,h⟩ := code_inside (l:=0) (ι:=ι) inside.symm
  rw [size,code.size] at h
  exact ⟨⟨F,K.size,h.split⟩,D,h,q⟩

end UltrametricPotentials.Moments.Flip

