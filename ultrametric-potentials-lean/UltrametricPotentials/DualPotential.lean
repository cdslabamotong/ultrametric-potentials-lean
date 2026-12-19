import DualLink

/-! An integer assignment on directed edges with zero sum around each
triangle is the difference of a single function on the sites. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Dual
open Delaunay Moments Finset
open scoped Classical

variable {n : ℕ} {p : Sites n} {b : Table n} {F : Finset (Set (Fin n))}
  {i j k l a c : Fin n} {S T : Set (Fin n)} {h : Plane → ℝ}
variable {D : Fin n → Fin n → ℤ}

def Skew (D : Fin n → Fin n → ℤ) : Prop := ∀ x y, D x y = -D y x

def curl (D : Fin n → Fin n → ℤ) (i j k : Fin n) : ℤ :=
  D i j + D j k + D k i

def ClosedOn (p : Sites n) (F : Finset (Set (Fin n))) (D : Fin n → Fin n → ℤ) : Prop :=
  ∀ x y z, LeftFace p F x y z → curl D x y z = 0

/-- The slope avoids the finite collection of forbidden projections. -/
theorem height_exists (hp : Function.Injective p) :
    ∃ h : Plane → ℝ, Flat h ∧ Function.Injective (h ∘ p) := by
  let slope (q : Fin n × Fin n) :=
    ((p q.2).1 - (p q.1).1) / ((p q.1).2 - (p q.2).2)
  obtain ⟨r,m⟩ := (Set.finite_range slope).bddAbove
  obtain ⟨t,ht⟩ := exists_gt r
  refine ⟨fun X => X.1 + t*X.2,⟨1,t,0,by intro X; ring⟩,?_⟩
  intro i j eq
  change (p i).1 + t*(p i).2 = (p j).1 + t*(p j).2 at eq
  by_cases e : (p i).2 = (p j).2
  · rw [e] at eq
    exact hp (Prod.ext (add_right_cancel eq) e)
  have d : t = slope (i,j) := (eq_div_iff (sub_ne_zero.mpr e)).mpr (by linarith)
  exact (not_le_of_gt ht (d.symm ▸ m (Set.mem_range_self (i,j)))).elim

theorem edge_of_members (s : S ∈ F) (a : i ∈ S) (b : j ∈ S) (d : i ≠ j) :
    Edge F i j := ⟨d,S,s,Set.pair_subset_iff.mpr ⟨a,b⟩⟩

theorem local_difference (u : Triangulates p F) (sk : Skew D) (cl : ClosedOn p F D)
    (s : S ∈ F) (a : i ∈ S) (b : j ∈ S) (c : k ∈ S) :
    D i j + D j k = D i k := by
  obtain ⟨x,y,z,rfl,pos,_⟩ := u.triangle S s
  have e := cl x y z ⟨pos,s⟩
  unfold curl at e
  have diff (v w : Fin n) (mv : v ∈ ({x,y,z} : Set (Fin n)))
      (mw : w ∈ ({x,y,z} : Set (Fin n))) : D v w = D x w - D x v := by
    have dv : v = x ∨ v = y ∨ v = z := mv
    have dw : w = x ∨ w = y ∨ w = z := mw
    have xx := sk x x
    have yy := sk y y
    have zz := sk z z
    have xy := sk x y
    have xz := sk x z
    have yz := sk y z
    rcases dv with v1|v1|v1 <;> rcases dw with w1|w1|w1 <;>
      rw [v1,w1] <;> omega
  linarith only [diff i j a b,diff j k b c,diff i k a c]

def Initial (p : Sites n) (h : Plane → ℝ) (U : Finset (Fin n)) : Prop :=
  ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, h (p y) < h (p x) → y ∈ U

def Integrates (F : Finset (Set (Fin n))) (D : Fin n → Fin n → ℤ)
    (U : Finset (Fin n)) (g : Fin n → ℤ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, Edge F x y → D x y = g y - g x

theorem extend_value (u : Triangulates p F) (f : Flat h)
    (sk : Skew D) (cl : ClosedOn p F D) {U : Finset (Fin n)}
    (low : ∀ x, h (p x) < h (p i) → x ∈ U)
    {g : Fin n → ℤ} (ig : Integrates F D U g) :
    ∃ z : ℤ, ∀ x, Edge F i x → h (p x) < h (p i) → g x - D i x = z := by
  let v := fun x => g x - D i x
  have agree : ∀ S ∈ F, i ∈ S → ∀ x ∈ S, h (p x) < h (p i) →
      ∀ y ∈ S, h (p y) < h (p i) → v x = v y := by
    intro S s a x mx dx y my dy
    by_cases xy : x = y
    · rw [xy]
    have e := ig x (low x dx) y (low y dy) (edge_of_members s mx my xy)
    unfold v
    linarith only [e,local_difference u sk cl s a mx my]
  by_cases e : ∃ x, Edge F i x ∧ h (p x) < h (p i)
  · obtain ⟨x,m,d⟩ := e
    exact ⟨v x,fun y a b => lower_link u f v agree a b m d⟩
  exact ⟨0,fun y a b => (e ⟨y,a,b⟩).elim⟩

/-- Add the highest remaining vertex to a solution on its predecessors. -/
theorem integrate_initial (u : Triangulates p F) (f : Flat h)
    (inj : Function.Injective (h ∘ p)) (sk : Skew D) (cl : ClosedOn p F D)
    (U : Finset (Fin n)) (down : Initial p h U) :
    ∃ g, Integrates F D U g := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases m : U.Nonempty
    · obtain ⟨i,hi,top⟩ := exists_max_image U (h ∘ p) m
      have below (x) (hx : x ∈ U) (d : x ≠ i) : h (p x) < h (p i) :=
        lt_of_le_of_ne (top x hx) (fun e => d (inj e))
      have low (x) (d : h (p x) < h (p i)) : x ∈ U.erase i :=
        mem_erase.mpr ⟨fun e => lt_irrefl _ (e ▸ d),down hi d⟩
      have smaller : Initial p h (U.erase i) := by
        intro x hx y hy
        obtain ⟨ne,xu⟩ := mem_erase.mp hx
        exact low y (hy.trans (below x xu ne))
      obtain ⟨g,a⟩ := ih _ (erase_ssubset hi) smaller
      obtain ⟨z,b⟩ := extend_value u f sk cl low a
      let g' : Fin n → ℤ := fun x => if x = i then z else g x
      have atTop (x) (hx : x ∈ U) (e : Edge F i x) : D i x = g' x - g' i := by
        have d := b x e (below x hx e.1.symm)
        simp only [g',if_neg e.1.symm,if_true]
        omega
      refine ⟨g',?_⟩
      intro x hx y hy e
      by_cases xi : x = i
      · subst x
        exact atTop y hy e
      by_cases yi : y = i
      · subst y
        rw [sk x i,atTop x hx e.reverse]
        omega
      simp only [g',if_neg xi,if_neg yi]
      exact a x (mem_erase.mpr ⟨xi,hx⟩) y (mem_erase.mpr ⟨yi,hy⟩) e
    exact ⟨fun _ => 0,fun x hx => (m ⟨x,hx⟩).elim⟩

theorem potential (hp : Function.Injective p) (u : Triangulates p F)
    (sk : Skew D) (cl : ClosedOn p F D) :
    ∃ g : Fin n → ℤ, ∀ x y, Edge F x y → D x y = g y - g x := by
  obtain ⟨h,f,inj⟩ := height_exists hp
  obtain ⟨g,d⟩ := integrate_initial u f inj sk cl univ (fun _ _ _ _ => mem_univ _)
  exact ⟨g,fun x y => d x (mem_univ x) y (mem_univ y)⟩

/-- It suffices that the zero edges contain a connected spanning relation. -/
theorem zero_on_edges (hp : Function.Injective p) (u : Triangulates p F)
    (sk : Skew D) (cl : ClosedOn p F D) {R : Fin n → Fin n → Prop}
    (conn : ∀ x y, Relation.ReflTransGen R x y)
    (kept : ∀ ⦃x y⦄, R x y → Edge F x y) (zero : ∀ ⦃x y⦄, R x y → D x y = 0)
    (e : Edge F i j) : D i j = 0 := by
  obtain ⟨g,d⟩ := potential hp u sk cl
  have equal (x y : Fin n) (path : Relation.ReflTransGen R x y) : g x = g y := by
    induction path with
    | refl => rfl
    | @tail v w _ step ih =>
      have z := zero step
      rw [d v w (kept step)] at z
      exact ih.trans (sub_eq_zero.mp z).symm
  rw [d i j e,equal i j (conn i j),sub_self]

end UltrametricPotentials.Dual
