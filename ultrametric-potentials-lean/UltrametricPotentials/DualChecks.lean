import DualForest
import PlaneChecks

/-! Two nonvacuity tests. The square keeps a dual edge. A placement
with one interior site has a cycle before eligible crossings are removed. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Dual
open Delaunay Moments Finset
open scoped Classical

variable {n : ℕ} {p : Sites n} {b : Table n} {F : Finset (Set (Fin n))}
  {i j k l a c : Fin n} {S T : Set (Fin n)} {h : Plane → ℝ}
open EligibleExamples

theorem square_bridge {b : Table 4} (hb : IsBottleneck square b) :
    ∃ F, Triangulates square F ∧ Retains F square b ∧ (retained square b F).IsAcyclic ∧
      ∃ A B : Face F, (retained square b F).Adj A B ∧ (retained square b F).IsBridge s(A,B) := by
  obtain ⟨F,u,keep,e,_,_,_,_⟩ := square_test hb
  have ac := task_E3 square_inj hb u keep
  refine ⟨F,u,keep,ac,?_⟩
  have go (i j : Fin 4) (d : Edge F i j) (m : ¬ Eligible square b i j)
      (l : ∃ k, 0 < area (square i) (square j) (square k))
      (r : ∃ k, area (square i) (square j) (square k) < 0) :
      ∃ A B : Face F, (retained square b F).Adj A B ∧
        (retained square b F).IsBridge s(A,B) := by
    obtain ⟨A,B,a,_⟩ := interior_adjacency u hb d m l r
    exact ⟨A,B,a,SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp ac a⟩
  rcases (square_diagonal u e).1 with m|m
  · exact go 0 2 m (diagonals hb).1 ⟨3,by norm_num [square,three,area,Tight.orient]⟩
      ⟨1,by norm_num [square,area,Tight.orient]⟩
  exact go 1 3 m (diagonals hb).2 ⟨0,by norm_num [square,three,area,Tight.orient]⟩
    ⟨2,by norm_num [square,three,area,Tight.orient]⟩

def hub : Sites 4 := fun i =>
  if i.val = 3 then (-1,-1) else
    (if i.val = 1 then 1 else 0, if i.val = 2 then 1 else 0)

theorem hub_inj : Function.Injective hub := by
  intro i j
  fin_cases i <;> fin_cases j <;> intro h <;>
    obtain ⟨a,b⟩ := Prod.mk.inj h <;> norm_num [hub] at a b ⊢

theorem hub_spans : Spans hub :=
  ⟨0,1,2,by norm_num [hub,area,Tight.orient]⟩

theorem spokes {b : Table 4} (hb : IsBottleneck hub b) :
    Eligible hub b 0 1 ∧ Eligible hub b 0 2 ∧ Eligible hub b 0 3 := by
  refine ⟨EligibleGraph.nearest hb (by decide) ?_,EligibleGraph.nearest hb (by decide) ?_,
    (EligibleGraph.nearest hb (i := 3) (j := 0) (by decide) ?_).reverse hb⟩ <;>
    intro k <;> fin_cases k <;> norm_num [distSq,hub,three]
  decide

theorem hub_faces {b : Table 4} {F : Finset (Set (Fin 4))} (hb : IsBottleneck hub b)
    (u : Triangulates hub F) (keep : Retains F hub b) :
    ({0,1,2} : Set (Fin 4)) ∈ F ∧ ({0,2,3} : Set (Fin 4)) ∈ F ∧ ({0,3,1} : Set (Fin 4)) ∈ F := by
  obtain ⟨a,c,d⟩ := spokes hb
  refine ⟨?_,?_,?_⟩
  · obtain ⟨k,⟨pos,m⟩,_⟩ := (u.incidence (keep a)).mp
      ⟨2,by norm_num [hub,area,Tight.orient]⟩
    fin_cases k <;> first | exact m | norm_num [hub,three,area,Tight.orient] at pos
  · obtain ⟨k,⟨pos,m⟩,_⟩ := (u.incidence (keep c)).mp
      ⟨3,by norm_num [hub,three,area,Tight.orient]⟩
    fin_cases k <;> first | exact m | norm_num [hub,three,area,Tight.orient] at pos
  obtain ⟨k,⟨pos,m⟩,_⟩ := (u.incidence (keep d)).mp
    ⟨1,by norm_num [hub,three,area,Tight.orient]⟩
  fin_cases k <;> first | exact m | norm_num [hub,three,area,Tight.orient] at pos

theorem triangle_cycle {V : Type*} {G : SimpleGraph V} {x y z : V}
    (a : G.Adj x y) (d : G.Adj y z) (e : G.Adj z x) : ¬ G.IsAcyclic := by
  intro ac
  have m := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp ac a
  let path : G.Walk x y := .cons e.symm (.cons d.symm .nil)
  have mem := (SimpleGraph.isBridge_iff_adj_and_forall_walk_mem_edges.mp m).2 path
  simp [path,Sym2.eq_iff,a.ne,a.ne.symm,d.ne,d.ne.symm,e.ne,e.ne.symm] at mem

/-- On the same triangulation the unrestricted graph has a cycle
and the retained dual is a forest. -/
theorem hub_test :
    ∃ (b : Table 4) (F : Finset (Set (Fin 4))), IsBottleneck hub b ∧ Triangulates hub F ∧
      Retains F hub b ∧ ¬ (graph hub F (fun _ _ => False)).IsAcyclic ∧
      (retained hub b F).IsAcyclic := by
  obtain ⟨b,F,hb,_,u,_,keep,ac⟩ := plane_forest hub_inj hub_spans
  obtain ⟨a,c,d⟩ := hub_faces hb u keep
  let A : Face F := ⟨_,a⟩
  let B : Face F := ⟨_,c⟩
  let C : Face F := ⟨_,d⟩
  have ab : A ≠ B := by
    intro e
    have m : (1 : Fin 4) ∈ B.val := e ▸ (show (1 : Fin 4) ∈ A.val by simp [A])
    simp [B] at m
  have bc : B ≠ C := by
    intro e
    have m : (2 : Fin 4) ∈ C.val := e ▸ (show (2 : Fin 4) ∈ B.val by simp [B])
    simp [C] at m
  have ca : C ≠ A := by
    intro e
    have m : (3 : Fin 4) ∈ A.val := e ▸ (show (3 : Fin 4) ∈ C.val by simp [C])
    simp [A] at m
  refine ⟨b,F,hb,u,keep,triangle_cycle (x := A) (y := B) (z := C) ?_ ?_ ?_,ac⟩
  · exact (adj_iff u).mpr ⟨ab,0,2,by decide,by simp [A,B]⟩
  · exact (adj_iff u).mpr ⟨bc,0,3,by decide,by simp [B,C]⟩
  exact (adj_iff u).mpr ⟨ca,0,1,by decide,by simp [C,A]⟩

end UltrametricPotentials.Dual
