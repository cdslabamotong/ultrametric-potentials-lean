import DualSides

/-! An oriented dual step puts a unit of signed current on its
crossed primal edge. Summing around any face records the two ends. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Dual
open Delaunay Moments Finset
open scoped Classical

variable {n : ℕ} {p : Sites n} {b : Table n} {F : Finset (Set (Fin n))}
  {i j k l a c : Fin n} {S T : Set (Fin n)} {h : Plane → ℝ}
variable {A B C : Face F} {R : Fin n → Fin n → Prop}
variable {D : Fin n → Fin n → ℤ}

def mark (i j x y : Fin n) : ℤ := if x = i ∧ y = j then 1 else 0

def step (i j x y : Fin n) : ℤ := mark i j x y - mark j i x y

def delta (S T : Set (Fin n)) : ℤ := if S = T then 1 else 0

theorem step_skew (i j : Fin n) : Skew (step i j) := by
  intro x y
  have h (a b : Fin n) : mark a b y x = mark b a x y := by simp [mark,and_comm]
  rw [step,step,h i j,h j i]
  omega

theorem step_one (d : i ≠ j) : step i j i j = 1 := by simp [step,mark,d]

theorem step_away (m : ¬ (a = i ∧ c = j)) (v : ¬ (a = j ∧ c = i)) :
    step i j a c = 0 := by simp only [step,mark,if_neg m,if_neg v,sub_self]

theorem step_zero (m : ¬ R i j) (v : ¬ R j i) (z : R a c) : step i j a c = 0 :=
  step_away (by rintro ⟨rfl,rfl⟩; exact m z) (by rintro ⟨rfl,rfl⟩; exact v z)

theorem curl_mark (i j : Fin n) {x y z : Fin n} (pos : 0 < area (p x) (p y) (p z)) :
    curl (mark i j) x y z = if Turn i j x y z then 1 else 0 := by
  have xy : x ≠ y := fun e => by rw [e,repeatPair] at pos; exact lt_irrefl _ pos
  have yz : y ≠ z := fun e => by rw [e,repeatRight] at pos; exact lt_irrefl _ pos
  have zx : z ≠ x := fun e => by rw [e,repeatLeft] at pos; exact lt_irrefl _ pos
  by_cases a : x = i
  · subst i
    simp [curl,mark,Turn,xy.symm,zx]
  by_cases b : y = i
  · subst i
    simp [curl,mark,Turn,xy,yz.symm]
  by_cases c : z = i
  · subst i
    simp [curl,mark,Turn,yz,zx.symm]
  simp [curl,mark,Turn,a,b,c]

theorem curl_step (u : Triangulates p F) (v : OnLeft p A.val i j) (w : OnLeft p B.val j i)
    {x y z : Fin n} (d : LeftFace p F x y z) :
    curl (step i j) x y z = delta {x,y,z} A.val - delta {x,y,z} B.val := by
  have eq : curl (step i j) x y z = curl (mark i j) x y z - curl (mark j i) x y z := by
    simp only [curl,step]
    ring
  rw [eq,curl_mark _ _ d.1,curl_mark _ _ d.1]
  simp only [turn_iff u v d,turn_iff u w d,delta]

/-- Divergence of a dual walk with ends A and B, computed on the
positively oriented boundaries of primal triangles. -/
structure Current (p : Sites n) (R : Fin n → Fin n → Prop) (F : Finset (Set (Fin n)))
    (S T : Set (Fin n)) (D : Fin n → Fin n → ℤ) : Prop where
  skew : Skew D
  zero : ∀ ⦃x y⦄, R x y → D x y = 0
  balance : ∀ x y z, LeftFace p F x y z →
    curl D x y z = delta {x,y,z} S - delta {x,y,z} T

theorem unit_current (u : Triangulates p F) (v : OnLeft p A.val i j) (w : OnLeft p B.val j i)
    (m : ¬ R i j) (q : ¬ R j i) : Current p R F A.val B.val (step i j) where
  skew := step_skew i j
  zero := fun _ _ z => step_zero m q z
  balance := fun _ _ _ d => curl_step u v w d

theorem trivial_current (p : Sites n) (R : Fin n → Fin n → Prop) (F : Finset (Set (Fin n)))
    (S : Set (Fin n)) : Current p R F S S (fun _ _ => 0) where
  skew := by intro x y; simp
  zero := fun _ _ _ => rfl
  balance := by intro x y z _; simp [curl]

theorem Current.join {E : Fin n → Fin n → ℤ} {U : Set (Fin n)}
    (v : Current p R F S T D) (w : Current p R F T U E) :
    Current p R F S U (fun x y => D x y + E x y) where
  skew := by
    intro x y
    have a := v.skew x y
    have b := w.skew x y
    dsimp only
    omega
  zero := by
    intro x y h
    exact (congrArg₂ (· + ·) (v.zero h) (w.zero h)).trans (zero_add _)
  balance := by
    intro x y z d
    have a := v.balance x y z d
    have b := w.balance x y z d
    simp only [curl] at a b ⊢
    omega

/-- A connected protected graph forces any two currents with the same
ends to agree on every edge of the triangulation. -/
theorem Current.unique {E : Fin n → Fin n → ℤ}
    (v : Current p R F S T D) (w : Current p R F S T E)
    (hp : Function.Injective p) (u : Triangulates p F)
    (conn : ∀ x y, Relation.ReflTransGen R x y)
    (kept : ∀ ⦃x y⦄, R x y → Edge F x y) (e : Edge F i j) :
    D i j = E i j := by
  let G := fun x y => D x y - E x y
  have sk : Skew G := by
    intro x y
    have a := v.skew x y
    have b := w.skew x y
    unfold G
    omega
  have cl : ClosedOn p F G := by
    intro x y z d
    have a := (v.balance x y z d).trans (w.balance x y z d).symm
    unfold curl at *
    unfold G
    omega
  have zero : ∀ ⦃x y⦄, R x y → G x y = 0 := fun _ _ m =>
    sub_eq_zero.mpr ((v.zero m).trans (w.zero m).symm)
  exact sub_eq_zero.mp (zero_on_edges hp u sk cl conn kept zero e)

end UltrametricPotentials.Dual
