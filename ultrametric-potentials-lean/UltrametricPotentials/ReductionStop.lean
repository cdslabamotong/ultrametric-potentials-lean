import ReductionChain
/-! An actual finite chain reaches a positive disk, a zero edge,
or a flat face whose longest edge is on the boundary. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Reduce
open Intrinsic Perturb Vary
open scoped Classical
variable {α : Type} {Y : Type*} [MetricSpace Y] {p : α → Plane} {a b c d : α}
  {k t : ℝ} {f g : Plane → Y}
variable {A B C L R : Arm α} {S : Disk α} {Q : Rule α Y}

variable {U : Disk α}

def Rooted (p : α → Plane) (S : Disk α) (a b c : α) :=
  ∃ A B C, Route p S (focus a b c A B C)

theorem Rooted.turn (h : Rooted p S a b c) : Rooted p S b c a := by
  obtain ⟨A,B,C,u⟩ := h
  exact ⟨B,C,A,u.trans (.turn ..)⟩

theorem every_arm {P : α → α → α → Prop}
    (h : ∀ a b c, Rooted p S a b c → P a b c)
    (r : Route p S ⟨a,b,A,B⟩) : All P B b a := by
  induction B generalizing a b A with
  | side => trivial
  | fork L c R left right =>
    change Route p S (focus a b c A L R) at r
    have u := r.trans (.turn ..)
    have v := u.trans (.turn ..)
    exact ⟨h b c a ⟨_,_,_,u⟩,left (u.trans (.swap _)),right (v.trans (.swap _))⟩

theorem every_root {P : α → α → α → Prop}
    (h : ∀ a b c, Rooted p S a b c → P a b c) : Every P S :=
  ⟨every_arm h (Route.swap S),every_arm h (Route.stay S)⟩

def Flat (p : α → Plane) (S : Disk α) (a b c : α) :=
  Rooted p S a b c ∧ area (p a) (p b) (p c) = 0

theorem Flat.turn (h : Flat p S a b c) : Flat p S b c a :=
  ⟨h.1.turn,(rotate _ _ _).trans h.2⟩

theorem longest [Finite α] (ok : Valid p S) (h : ¬ Positive p S) :
    ∃ a b c, Flat p S a b c ∧
      ∀ i j l, Flat p S i j l → length (p i) (p j) ≤ length (p a) (p b) := by
  let F : Set (α × α × α) := {x | Flat p S x.1 x.2.1 x.2.2}
  have ne : F.Nonempty := by
    by_contra bad
    apply h
    apply every_root (p:=p)
    intro a b c u
    obtain ⟨A,B,C,r⟩ := u
    exact lt_of_le_of_ne (focus_valid.mp (r.valid ok)).1 (fun e =>
      bad ⟨(a,b,c),⟨⟨A,B,C,r⟩,e.symm⟩⟩)
  have fin := Set.toFinite F
  obtain ⟨⟨a,b,c⟩,m,v⟩ := fin.toFinset.exists_max_image (fun z => length (p z.1) (p z.2.1))
    ⟨ne.choose,fin.mem_toFinset.mpr ne.choose_spec⟩
  exact ⟨a,b,c,fin.mem_toFinset.mp m,fun i j l t => v (i,j,l) (fin.mem_toFinset.mpr t)⟩

inductive Stop (p : α → Plane) : Disk α → Prop
  | positive {S} (h : Positive p S) : Stop p S
  | zero {a b c A B C} (h : p a = p b) : Stop p (focus a b c A B C)
  | boundary {a b c B C t} (ne : p a ≠ p b) (ht : t ∈ Set.Ioo (0:ℝ) 1)
      (e : p c = point (p a) (p b) t) : Stop p (focus a b c .side B C)

theorem terminal [Finite α] (ok : Valid p S)
    (minim : ∀ U, Route p S U → mass p S ≤ mass p U) :
    ∃ T, Route p S T ∧ Stop p T := by
  by_cases pos : Positive p S
  · exact ⟨S,.stay _,.positive pos⟩
  obtain ⟨a,b,c,f,maxim⟩ := longest ok pos
  obtain ⟨A,B,C,r⟩ := f.1
  by_cases ab : p a = p b
  · exact ⟨_,r,.zero ab⟩
  by_cases bc : p b = p c
  · exact ⟨_,r.trans (.turn ..),.zero bc⟩
  by_cases ca : p c = p a
  · exact ⟨_,(r.trans (.turn ..)).trans (.turn ..),.zero ca⟩
  have onSide := diameter ab f.2 (maxim _ _ _ f.turn) (maxim _ _ _ f.turn.turn)
  obtain ⟨t,ht,e⟩ := internal onSide bc ca
  cases A with
  | side => exact ⟨_,r,.boundary ab ht e⟩
  | fork L d R =>
    have v := (focus_valid.mp (r.valid ok)).2.1.1
    have bound (h : area (p a) (p d) (p b) = 0) :
        length (p a) (p d) ≤ length (p a) (p b) ∧ length (p d) (p b) ≤ length (p a) (p b) := by
      have z : Flat p S a d b := by
        have u : Route p S (focus b a d (.fork B c C) L R) := r.trans (.swap _)
        exact ⟨⟨_,_,_,u.trans (.turn ..)⟩,h⟩
      exact ⟨maxim _ _ _ z,maxim _ _ _ z.turn⟩
    have bad := flip_drop (B:=B) (C:=C) (L:=L) (R:=R) ab ht e v bound
    exact False.elim (not_le.mpr bad
      (r.mass_le.trans (minim _ (r.trans (.replace ht e bad)))))

theorem finite_reduction [Finite α] (ok : Valid p S) :
    ∃ T, Route p S T ∧ Valid p T ∧ T.size = S.size ∧ Stop p T := by
  obtain ⟨U,u,m⟩ := minimum_route p S
  obtain ⟨T,r,h⟩ := terminal (u.valid ok) (fun V h => m V (u.trans h))
  exact ⟨T,u.trans r,(u.trans r).valid ok,(u.trans r).size,h⟩

end UltrametricPotentials.Moments.Reduce
