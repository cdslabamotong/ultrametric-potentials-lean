import TreeBranches

/-! An oriented attachment is determined by its two incident faces.
A rooted piece can have an external neighbor only across its base. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Assembly
open Delaunay Dual Finset
open scoped Classical
variable {n : ℕ} {p : Sites n} {b : Table n} {F : Finset (Set (Fin n))}
  {A B C X Y : Face F} {i j k x y : Fin n} {U W Z : Finset (Face F)}

def Across (p : Sites n) (b : Table n) (A : Face F) (i j : Fin n) (B : Face F) : Prop :=
  OnLeft p A.val i j ∧ OnLeft p B.val j i ∧ ¬ Eligible p b i j ∧ ¬ Eligible p b j i

def Free (p : Sites n) (b : Table n) (A : Face F) (i j : Fin n) : Prop :=
  ∀ B, ¬ Across p b A i j B

theorem Across.rev (e : Across p b A i j B) : Across p b B j i A :=
  ⟨e.2.1,e.1,e.2.2.2,e.2.2.1⟩

theorem Across.adj (e : Across p b A i j B) : (retained p b F).Adj A B := ⟨i,j,e⟩

theorem Across.unique (e : Across p b A i j B) (u : Triangulates p F)
    (d : Across p b A i j C) : B = C :=
  Subtype.ext (e.2.1.unique d.2.1 u B.property C.property)

theorem Across.same (e : Across p b A i j B) (d : Across p b A x y B) :
    i = x ∧ j = y := by
  have eq := (common_pair e.1 e.2.1).symm.trans (common_pair d.1 d.2.1)
  have a : i ∈ ({x,y} : Set (Fin n)) := by rw [← eq]; simp
  have c : j ∈ ({x,y} : Set (Fin n)) := by rw [← eq]; simp
  have m : j = x ∨ j = y := c
  rcases (show i = x ∨ i = y from a) with rfl|rfl <;> rcases m with h|h
  · exact (e.1.ends.2.2 h.symm).elim
  · exact ⟨rfl,h⟩
  · subst x
    exact (e.1.opposite d.1 rfl).elim
  exact (e.1.ends.2.2 h.symm).elim

/-- The base runs from i to j in the recursive arm. The positive
orientation of its root triangle traverses the base from j to i. -/
structure Rooted (p : Sites n) (b : Table n) (U : Finset (Face F))
    (A : Face F) (i j : Fin n) : Prop where
  piece : Piece (retained p b F) U A
  base : OnLeft p A.val j i
  beyond : ∀ B, Across p b A j i B → B ∉ U
  outer : ∀ B, (retained p b F).Adj A B → B ∉ U → Across p b A j i B

theorem Rooted.inside (t : Rooted p b U A i j) (e : Across p b A x y B)
    (d : ¬ (x = j ∧ y = i)) : B ∈ U :=
  by_contra fun h => d (e.same (t.outer B e.adj h))

theorem Rooted.child (t : Rooted p b U A i j) (u : Triangulates p F)
    (ac : (retained p b F).IsAcyclic) (e : Across p b A x y B)
    (d : ¬ (x = j ∧ y = i)) :
    Rooted p b (branch (retained p b F) U A B) B x y := by
  have sub := t.piece.child ac (t.inside e d) e.adj
  refine ⟨sub,e.2.1,?_,?_⟩
  · intro C v m
    exact (mem_branch.mp m).1.1 (v.unique u e.rev)
  intro C h no
  have eq := t.piece.outside sub.root h no
  rw [eq]
  exact e.rev

theorem Rooted.apex (t : Rooted p b U A i j) :
    ∃ k, A.val = {i,k,j} ∧ 0 < Moments.area (p i) (p k) (p j) := by
  obtain ⟨k,d,v⟩ := t.base
  exact ⟨k,by rw [d,Set.insert_comm j i,Set.pair_comm j k],by rw [Moments.rotate]; exact v⟩

theorem base_exists (u : Triangulates p F) (ac : (retained p b F).IsAcyclic)
    (D : (retained p b F).ConnectedComponent) :
    ∃ A ∈ D.supp, ∃ i j, OnLeft p A.val j i ∧ Free p b A j i := by
  obtain ⟨A,m,leaf⟩ := leaf_exists ac D
  obtain ⟨i,j,k,s,d,_⟩ := u.triangle _ A.property
  have h : OnLeft p A.val i j := ⟨k,s,d⟩
  have l : OnLeft p A.val j k := by
    rw [s]
    exact (show Turn j k i j k from Or.inr (Or.inl ⟨rfl,rfl⟩)).left d
  refine ⟨A,m,?_⟩
  by_cases e : ∃ B, Across p b A i j B
  · obtain ⟨B,v⟩ := e
    refine ⟨k,j,l,?_⟩
    intro C w
    have eq := leaf B C v.adj w.adj
    subst C
    exact h.ends.2.2 (v.same w).1
  exact ⟨j,i,h,fun B v => e ⟨B,v⟩⟩

theorem root_component (D : (retained p b F).ConnectedComponent) (m : A ∈ D.supp)
    (a : OnLeft p A.val j i) (d : Free p b A j i) :
    Rooted p b D.supp.toFinset A i j :=
  ⟨whole D m,a,fun B e => (d B e).elim,fun _ e out =>
    (out (Set.mem_toFinset.mpr ((D.mem_supp_congr_adj e).mp m))).elim⟩

end UltrametricPotentials.Assembly
