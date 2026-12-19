import TreeSides

/-! The two remaining positive sides at a root split the other
triangles into disjoint sets. A free side gives the empty set. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Assembly
open Delaunay Dual Finset
open scoped Classical
variable {n : ℕ} {p : Sites n} {b : Table n} {F : Finset (Set (Fin n))}
  {A B C X Y : Face F} {i j k x y : Fin n} {U W Z : Finset (Face F)}

def slot (p : Sites n) (b : Table n) (U : Finset (Face F)) (A : Face F)
    (i j : Fin n) : Finset (Face F) :=
  U.filter fun X => ∃ B, Across p b A i j B ∧ X ∈ branch (retained p b F) U A B

theorem mem_slot : X ∈ slot p b U A i j ↔
    ∃ B, Across p b A i j B ∧ X ∈ branch (retained p b F) U A B := by
  rw [slot,mem_filter]
  exact ⟨And.right,fun h => ⟨by obtain ⟨_,_,m⟩ := h; exact branch_sub _ _ _ _ m,h⟩⟩

theorem slot_branch (u : Triangulates p F) (e : Across p b A i j B) (U : Finset (Face F)) :
    slot p b U A i j = branch (retained p b F) U A B := by
  ext X
  rw [mem_slot]
  constructor
  · rintro ⟨C,d,m⟩
    rwa [← e.unique u d] at m
  exact fun m => ⟨B,e,m⟩

theorem slot_empty (v : Free p b A i j) (U : Finset (Face F)) :
    slot p b U A i j = ∅ := by
  apply Finset.eq_empty_of_forall_not_mem
  intro X h
  obtain ⟨B,m,_⟩ := mem_slot.mp h
  exact v B m

theorem root_out : A ∉ slot p b U A i j := by
  intro m
  obtain ⟨_,_,h⟩ := mem_slot.mp m
  exact (mem_branch.mp h).1.1 rfl

theorem slots_disjoint (ac : (retained p b F).IsAcyclic)
    (d : ¬ (i = x ∧ j = y)) (U : Finset (Face F)) (A : Face F) :
    Disjoint (slot p b U A i j) (slot p b U A x y) := by
  apply Finset.disjoint_left.mpr
  intro X h m
  obtain ⟨B,e,l⟩ := mem_slot.mp h
  obtain ⟨C,v,r⟩ := mem_slot.mp m
  have eq := branch_unique ac e.adj v.adj l r
  subst C
  exact d (e.same v)

theorem Rooted.partition (t : Rooted p b U A i j) (u : Triangulates p F)
    (s : A.val = {i,k,j}) (pos : 0 < Moments.area (p i) (p k) (p j)) :
    U = insert A (slot p b U A i k ∪ slot p b U A k j) := by
  ext X
  rw [mem_insert,mem_union]
  constructor
  · intro m
    rcases t.piece.cover m with rfl|⟨B,v,⟨x,y,d⟩,l⟩
    · exact .inl rfl
    have e : Across p b A x y B := d
    have triangle : LeftFace p F i k j := ⟨pos,by rw [← s]; exact A.property⟩
    have r := (turn_iff u e.1 triangle).mpr s.symm
    right
    rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl (mem_slot.mpr ⟨B,e,l⟩)
    · exact .inr (mem_slot.mpr ⟨B,e,l⟩)
    exact (t.beyond B e v).elim
  rintro (rfl|m|m)
  · exact t.piece.root
  · exact (mem_filter.mp m).1
  exact (mem_filter.mp m).1

theorem Rooted.count (t : Rooted p b U A i j) (u : Triangulates p F)
    (ac : (retained p b F).IsAcyclic)
    (s : A.val = {i,k,j}) (pos : 0 < Moments.area (p i) (p k) (p j)) :
    U.card = (slot p b U A i k).card + (slot p b U A k j).card + 1 := by
  have ne : i ≠ k := by rintro rfl; simp at pos
  have d := slots_disjoint (i:=i) (j:=k) (x:=k) (y:=j) ac (fun e => ne e.1) U A
  calc
    U.card = (insert A (slot p b U A i k ∪ slot p b U A k j)).card :=
      congrArg Finset.card (t.partition u s pos)
    _ = _ := by rw [card_insert_of_not_mem (by simp [root_out]),card_union_of_disjoint d]

end UltrametricPotentials.Assembly
