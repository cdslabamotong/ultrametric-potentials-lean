import PatchGluing
/-! A cut into two rooted triangulations. A bare side has no triangular face.
Every terminal side is tested with its full parametrized trace. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Reduce
open Intrinsic Perturb Vary
open scoped Classical
variable {α : Type} {Y : Type*} [MetricSpace Y] {p : α → Plane} {a b c d : α}
  {k t : ℝ} {f g : Plane → Y}

inductive Arm (α : Type)
  | side
  | fork (l : Arm α) (m : α) (r : Arm α)

structure Disk (α : Type) where
  a : α
  b : α
  left : Arm α
  right : Arm α

def focus (a b c : α) (A B C : Arm α) : Disk α := ⟨a,b,A,.fork B c C⟩
def Disk.swap (S : Disk α) : Disk α := ⟨S.b,S.a,S.right,S.left⟩

abbrev Rule (α : Type) (Y : Type*) := α → α → (Plane → Y) → Prop
variable {A B C L R : Arm α} {S : Disk α} {Q : Rule α Y}

/-- Terminal predicates are inspected only through restrictions to their side. -/
def Accept (p : α → Plane) (k : ℝ) (Q : Rule α Y) (a b : α) (f : Plane → Y) :=
  Short k (seg (p a) (p b)) f ∧ ∃ g, Q a b g ∧ Set.EqOn f g (seg (p a) (p b))

def Fits (p : α → Plane) (k : ℝ) (Q : Rule α Y) :
    Arm α → α → α → (Plane → Y) → Prop
  | .side, a,b,f => Accept p k Q a b f
  | .fork L c R,a,b,f => ∃ g, Short k (tri (p a) (p c) (p b)) g ∧
      Set.EqOn f g (seg (p a) (p b)) ∧ Fits p k Q L a c g ∧ Fits p k Q R c b g

def Solves (p : α → Plane) (k : ℝ) (Q : Rule α Y) (S : Disk α) :=
  ∃ f, Fits p k Q S.left S.a S.b f ∧ Fits p k Q S.right S.b S.a f

theorem Fits.change (h : Fits p k Q A a b f) (e : Set.EqOn g f (seg (p a) (p b))) :
    Fits p k Q A a b g := by
  cases A with
  | side =>
    obtain ⟨u,q,v,w⟩ := (show Accept _ _ _ _ _ _ from h)
    exact ⟨u.change e.symm,q,v,e.trans w⟩
  | fork =>
    rw [Fits] at h ⊢
    obtain ⟨q,u,v,w⟩ := h
    exact ⟨q,u,e.trans v,w⟩

theorem Fits.short (h : Fits p k Q A a b f) : Short k (seg (p a) (p b)) f := by
  cases A with
  | side => exact (show Accept _ _ _ _ _ _ from h).1
  | fork L c R =>
    rw [Fits] at h
    obtain ⟨g,u,v,_⟩ := h
    exact (u.sub (by rw [seg_swap]; exact edge₃ _ _ _)).change v.symm

theorem solve_swap : Solves p k Q S.swap ↔ Solves p k Q S := by
  simp only [Solves,Disk.swap,and_comm]

theorem focus_iff : Solves p k Q (focus a b c A B C) ↔
    ∃ f, Short k (tri (p a) (p b) (p c)) f ∧ Fits p k Q A a b f ∧
      Fits p k Q B b c f ∧ Fits p k Q C c a f := by
  simp only [Solves,focus,Fits,rotate_tri (p a) (p b) (p c)]
  constructor
  · rintro ⟨f,h,g,u,e,v⟩
    exact ⟨g,u,h.change (by rw [seg_swap]; exact e.symm),v⟩
  rintro ⟨f,h,g,v⟩
  exact ⟨f,g,f,h,Set.eqOn_refl _ _,v⟩

theorem solve_turn :
    Solves p k Q (focus b c a B C A) ↔ Solves p k Q (focus a b c A B C) := by
  rw [focus_iff,focus_iff,rotate_tri]
  constructor
  · rintro ⟨f,h,l,m,r⟩; exact ⟨f,h,r,l,m⟩
  rintro ⟨f,h,l,m,r⟩; exact ⟨f,h,m,r,l⟩

def Arm.size : Arm α → ℕ
  | .side => 0
  | .fork L _ R => L.size + R.size + 1

def Disk.size (S : Disk α) := S.left.size + S.right.size

def All (P : α → α → α → Prop) : Arm α → α → α → Prop
  | .side,_,_ => True
  | .fork L c R,a,b => P a c b ∧ All P L a c ∧ All P R c b

def Every (P : α → α → α → Prop) (S : Disk α) :=
  All P S.left S.a S.b ∧ All P S.right S.b S.a

def Valid (p : α → Plane) := Every (fun a b c => 0 ≤ area (p a) (p b) (p c))
def Positive (p : α → Plane) := Every (fun a b c => 0 < area (p a) (p b) (p c))
def charge (a b c : Plane) :=
  if area a b c = 0 then length a b + length b c + length c a else 0
def cost (p : α → Plane) : Arm α → α → α → ℝ
  | .side,_,_ => 0
  | .fork L c R,a,b => charge (p a) (p c) (p b) + cost p L a c + cost p R c b

def mass (p : α → Plane) (S : Disk α) :=
  cost p S.left S.a S.b + cost p S.right S.b S.a

theorem rot_charge (x y z : Plane) : charge y z x = charge x y z := by
  rw [charge,charge,rotate,show length y z + length z x + length x y =
    length x y + length y z + length z x by ring]

theorem focus_mass :
    mass p (focus a b c A B C) =
      charge (p a) (p b) (p c) + cost p A a b + cost p B b c + cost p C c a := by
  simp only [mass,focus,cost,rot_charge (p a) (p b) (p c)]
  ring

theorem focus_valid : Valid p (focus a b c A B C) ↔
    0 ≤ area (p a) (p b) (p c) ∧ All (fun i j l => 0 ≤ area (p i) (p j) (p l)) A a b ∧
    All (fun i j l => 0 ≤ area (p i) (p j) (p l)) B b c ∧
    All (fun i j l => 0 ≤ area (p i) (p j) (p l)) C c a := by
  simp only [Valid,Every,focus,All,rotate (p a) (p b) (p c),and_left_comm]


end UltrametricPotentials.Moments.Reduce
