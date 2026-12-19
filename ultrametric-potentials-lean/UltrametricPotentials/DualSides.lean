import DualPotential

/-! Ordered sides and their two possible incident triangles. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Dual
open Delaunay Moments Finset
open scoped Classical

variable {n : ℕ} {p : Sites n} {b : Table n} {F : Finset (Set (Fin n))}
  {i j k l a c : Fin n} {S T : Set (Fin n)} {h : Plane → ℝ}

abbrev Face (F : Finset (Set (Fin n))) := {S : Set (Fin n) // S ∈ F}
variable {A B C : Face F} {R : Fin n → Fin n → Prop}

/-- A is incident on the left of the directed edge from i to j. -/
def OnLeft (p : Sites n) (S : Set (Fin n)) (i j : Fin n) : Prop :=
  ∃ k, S = {i,j,k} ∧ 0 < area (p i) (p j) (p k)

def Turn (i j x y z : Fin n) : Prop :=
  (x = i ∧ y = j) ∨ (y = i ∧ z = j) ∨ (z = i ∧ x = j)

theorem OnLeft.ends (v : OnLeft p S i j) : i ∈ S ∧ j ∈ S ∧ i ≠ j := by
  obtain ⟨k,rfl,pos⟩ := v
  exact ⟨by simp,by simp,fun e => by rw [e,repeatPair] at pos; exact lt_irrefl _ pos⟩

theorem OnLeft.edge (v : OnLeft p S i j) (s : S ∈ F) : Edge F i j :=
  edge_of_members s v.ends.1 v.ends.2.1 v.ends.2.2

theorem OnLeft.opposite (v : OnLeft p S i j) (w : OnLeft p T j i) : S ≠ T := by
  obtain ⟨k,rfl,d⟩ := v
  obtain ⟨l,rfl,e⟩ := w
  intro eq
  have m : k ∈ ({j,i,l} : Set (Fin n)) := by rw [← eq]; simp
  rcases (show k = j ∨ k = i ∨ k = l from m) with rfl|rfl|rfl
  · simp at d
  · simp at d
  rw [Moments.flip] at e
  exact not_lt_of_ge (neg_nonpos.mpr d.le) e

theorem OnLeft.unique (v : OnLeft p S i j) (w : OnLeft p T i j)
    (u : Triangulates p F) (s : S ∈ F) (t : T ∈ F) : S = T := by
  have a := v.edge s
  obtain ⟨k,rfl,d⟩ := v
  obtain ⟨l,rfl,e⟩ := w
  have one := (u.incidence a).mp ⟨k,d⟩
  have kl : k = l := one.unique (show LeftFace p F i j k from ⟨d,s⟩)
    (show LeftFace p F i j l from ⟨e,t⟩)
  rw [kl]

theorem turn_or {x y z : Fin n} (a : i ∈ ({x,y,z} : Set (Fin n)))
    (d : j ∈ ({x,y,z} : Set (Fin n))) (ne : i ≠ j) :
    Turn i j x y z ∨ Turn j i x y z := by
  rcases (show i = x ∨ i = y ∨ i = z from a) with u|u|u <;>
    rcases (show j = x ∨ j = y ∨ j = z from d) with v|v|v <;>
    subst i <;> subst j <;> simp [Turn] at ne ⊢

theorem Turn.left {x y z : Fin n} (r : Turn i j x y z)
    (pos : 0 < area (p x) (p y) (p z)) : OnLeft p {x,y,z} i j := by
  rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨z,rfl,pos⟩
  · exact ⟨x,by rw [Set.insert_comm x y,Set.pair_comm x z],by rw [rotate]; exact pos⟩
  exact ⟨y,by rw [Set.insert_comm z x,Set.pair_comm z y],by rw [← rotate (p z)]; exact pos⟩

theorem side_or (u : Triangulates p F) (s : S ∈ F) (a : i ∈ S) (d : j ∈ S) (ne : i ≠ j) :
    OnLeft p S i j ∨ OnLeft p S j i := by
  obtain ⟨x,y,z,rfl,pos,_⟩ := u.triangle S s
  exact (turn_or a d ne).imp (fun h => h.left pos) (fun h => h.left pos)

/-- Count the occurrence of an ordered side in the positive boundary
of another triangle. Incidence uniqueness identifies that triangle. -/
theorem turn_iff (u : Triangulates p F) (v : OnLeft p A.val i j)
    {x y z : Fin n} (d : LeftFace p F x y z) :
    Turn i j x y z ↔ ({x,y,z} : Set (Fin n)) = A.val := by
  constructor
  · intro m
    exact (m.left d.1).unique v u d.2 A.property
  intro eq
  rw [← eq] at v
  rcases turn_or v.ends.1 v.ends.2.1 v.ends.2.2 with h|h
  · exact h
  exact (v.opposite (h.left d.1) rfl).elim

/-- A protected primal relation R blocks a crossing in either orientation. -/
def Crossing (p : Sites n) (R : Fin n → Fin n → Prop) (S T : Set (Fin n)) : Prop :=
  ∃ i j, OnLeft p S i j ∧ OnLeft p T j i ∧ ¬ R i j ∧ ¬ R j i

theorem Crossing.reverse (m : Crossing p R S T) : Crossing p R T S := by
  obtain ⟨x,y,a,d,v,w⟩ := m
  exact ⟨y,x,d,a,w,v⟩

theorem Crossing.ne (m : Crossing p R S T) : S ≠ T := by
  obtain ⟨_,_,a,d,_⟩ := m
  exact a.opposite d

theorem crossing_of_shared (u : Triangulates p F) (s : S ∈ F) (t : T ∈ F) (ne : S ≠ T)
    (d : i ≠ j) (a : i ∈ S) (c : j ∈ S) (v : i ∈ T) (w : j ∈ T)
    (m : ¬ R i j) (q : ¬ R j i) : Crossing p R S T := by
  rcases side_or u s a c d with r|r <;> rcases side_or u t v w d with z|z
  · exact (ne (r.unique z u s t)).elim
  · exact ⟨i,j,r,z,m,q⟩
  · exact ⟨j,i,r,z,q,m⟩
  exact (ne (r.unique z u s t)).elim

end UltrametricPotentials.Dual
