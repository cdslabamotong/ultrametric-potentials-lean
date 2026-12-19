import DualBridges

/-!
# Draft 8, Section 6.4, Task E3

Triangles are adjacent across precisely the ineligible interior sides.
Every component of this graph is a tree, including an isolated face.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Dual
open Delaunay Moments Finset
open scoped Classical

variable {n : ℕ} {p : Sites n} {b : Table n} {F : Finset (Set (Fin n))}
  {i j k l a c : Fin n} {S T : Set (Fin n)} {h : Plane → ℝ}
variable {A B C : Face F} {R : Fin n → Fin n → Prop}

def retained (p : Sites n) (b : Table n) (F : Finset (Set (Fin n))) :
    SimpleGraph (Face F) := graph p F (Eligible p b)

theorem common_pair (v : OnLeft p S i j) (w : OnLeft p T j i) :
    S ∩ T = {i,j} := by
  have ne := v.opposite w
  obtain ⟨k,rfl,_⟩ := v
  obtain ⟨l,rfl,_⟩ := w
  have kl : k ≠ l := fun e => ne (by rw [e,Set.insert_comm i j])
  ext x
  simp only [Set.mem_inter_iff,Set.mem_insert_iff,Set.mem_singleton_iff]
  by_cases a : x = i
  · simp [a]
  by_cases d : x = j
  · simp [d]
  simp only [a,d,false_or]
  exact ⟨fun h => kl (h.1.symm.trans h.2),False.elim⟩

/-- Verify that the graph definition agrees in both directions with
the manuscript's rule, expressed without choosing orientations. -/
theorem retained_iff (u : Triangulates p F) (hb : IsBottleneck p b) :
    (retained p b F).Adj A B ↔ A ≠ B ∧
      ∃ i j, i ≠ j ∧ A.val ∩ B.val = {i,j} ∧ ¬ Eligible p b i j := by
  constructor
  · rintro ⟨i,j,v,w,d,_⟩
    exact ⟨fun e => v.opposite w (congrArg Subtype.val e),
      i,j,v.ends.2.2,common_pair v w,d⟩
  rintro ⟨ne,i,j,d,eq,m⟩
  have a : i ∈ A.val ∩ B.val := by rw [eq]; simp
  have c : j ∈ A.val ∩ B.val := by rw [eq]; simp
  exact (adj_iff u).mpr ⟨ne,i,j,d,a.1,c.1,a.2,c.2,m,fun e => m (e.reverse hb)⟩

theorem shared_side (u : Triangulates p F) (adj : (retained p b F).Adj A B) :
    ∃ i j, Edge F i j ∧ ¬ Eligible p b i j ∧ OnLeft p A.val i j ∧ OnLeft p B.val j i ∧
      cell p A.val ∩ cell p B.val = segment ℝ (p i) (p j) := by
  obtain ⟨i,j,v,w,m,_⟩ := adj
  refine ⟨i,j,v.edge A.property,m,v,w,?_⟩
  rw [u.meet ⟨_,A.property,Set.Subset.rfl⟩ ⟨_,B.property,Set.Subset.rfl⟩,
    common_pair v w,cell_pair]

/-- Every ineligible interior edge really occurs in the graph. -/
theorem interior_adjacency (u : Triangulates p F) (hb : IsBottleneck p b)
    (e : Edge F i j) (d : ¬ Eligible p b i j)
    (left : ∃ k, 0 < area (p i) (p j) (p k)) (right : ∃ k, area (p i) (p j) (p k) < 0) :
    ∃ A B : Face F, (retained p b F).Adj A B ∧ A.val ∩ B.val = {i,j} := by
  obtain ⟨⟨k,⟨a,c⟩,_⟩,⟨l,⟨v,w⟩,_⟩⟩ := u.interior e left right
  let A : Face F := ⟨_,c⟩
  let B : Face F := ⟨_,w⟩
  have x : OnLeft p A.val i j := ⟨k,rfl,a⟩
  have y : OnLeft p B.val j i := ⟨l,rfl,v⟩
  exact ⟨A,B,⟨i,j,x,y,d,fun z => d (z.reverse hb)⟩,common_pair x y⟩

/-- Dual forest lemma for every triangulation satisfying the output
conditions of E2. No empty-circle hypothesis is used here. -/
theorem task_E3 (hp : Function.Injective p) (hb : IsBottleneck p b)
    (u : Triangulates p F) (keep : Retains F p b) :
    (retained p b F).IsAcyclic :=
  forest hp u hb.eligible_connected keep

theorem component_tree (hp : Function.Injective p) (hb : IsBottleneck p b)
    (u : Triangulates p F) (keep : Retains F p b)
    (C : (retained p b F).ConnectedComponent) :
    ((retained p b F).induce C.supp).IsTree := by
  refine ⟨C.connected_induce_supp,?_⟩
  let f := (SimpleGraph.Embedding.induce (G := retained p b F) C.supp).toHom
  have inj : Function.Injective f := Subtype.val_injective
  intro x walk cycle
  exact task_E3 hp hb u keep (walk.map f) (cycle.map inj)

theorem unique_path (hp : Function.Injective p) (hb : IsBottleneck p b)
    (u : Triangulates p F) (keep : Retains F p b) (m : (retained p b F).Reachable A B) :
    ∃! q : (retained p b F).Walk A B, q.IsPath := by
  obtain ⟨q,a⟩ := m.exists_isPath
  refine ⟨q,a,fun r d => ?_⟩
  exact congrArg Subtype.val ((task_E3 hp hb u keep).path_unique ⟨r,d⟩ ⟨q,a⟩)

/-- Combined E1–E3, with no supplied bottleneck table, graph, or faces. -/
theorem plane_forest (hp : Function.Injective p) (span : Spans p) :
    ∃ (b : Table n) (F : Finset (Set (Fin n))), IsBottleneck p b ∧
      EligibleGraph.PlaneGraph p b ∧ Triangulates p F ∧ EmptyCircles p F ∧
      Retains F p b ∧ (retained p b F).IsAcyclic := by
  obtain ⟨b,F,hb,pl,u,empty,keep⟩ := plane_data hp span
  exact ⟨b,F,hb,pl,u,empty,keep,task_E3 hp hb u keep⟩

end UltrametricPotentials.Dual
