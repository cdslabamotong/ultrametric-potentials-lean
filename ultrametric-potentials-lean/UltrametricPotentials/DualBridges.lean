import DualCurrent
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! The retained dual is an actual Mathlib simple graph on the
triangles. Each retained adjacency is a bridge. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Dual
open Delaunay Moments Finset
open scoped Classical

variable {n : ℕ} {p : Sites n} {b : Table n} {F : Finset (Set (Fin n))}
  {i j k l a c : Fin n} {S T : Set (Fin n)} {h : Plane → ℝ}
variable {A B C : Face F} {R : Fin n → Fin n → Prop}

/-- Join two triangles across a common interior edge exactly when
neither direction of that edge belongs to the protected relation. -/
def graph (p : Sites n) (F : Finset (Set (Fin n))) (R : Fin n → Fin n → Prop) :
    SimpleGraph (Face F) where
  Adj := fun A B => Crossing p R A.val B.val
  symm := fun _ _ m => m.reverse
  loopless := fun _ m => m.ne rfl

theorem adj_iff (u : Triangulates p F) :
    (graph p F R).Adj A B ↔ A ≠ B ∧ ∃ i j, i ≠ j ∧
      i ∈ A.val ∧ j ∈ A.val ∧ i ∈ B.val ∧ j ∈ B.val ∧ ¬ R i j ∧ ¬ R j i := by
  constructor
  · rintro ⟨i,j,v,w,m,q⟩
    exact ⟨fun e => v.opposite w (congrArg Subtype.val e),i,j,v.ends.2.2,
      v.ends.1,v.ends.2.1,w.ends.2.1,w.ends.1,m,q⟩
  rintro ⟨ne,i,j,d,a,c,v,w,m,q⟩
  exact crossing_of_shared u A.property B.property (fun e => ne (Subtype.ext e)) d a c v w m q

/-- A dual step different from the specified adjacency contributes
zero on that adjacency's primal edge, in either orientation. -/
theorem other_step {X Y : Face F} (u : Triangulates p F)
    (v : OnLeft p A.val i j) (w : OnLeft p B.val j i)
    (x : OnLeft p X.val a c) (y : OnLeft p Y.val c a)
    (diff : s(A,B) ≠ s(X,Y)) : step a c i j = 0 := by
  apply step_away
  · rintro ⟨rfl,rfl⟩
    exact diff (Sym2.eq_iff.mpr (.inl
      ⟨Subtype.ext (v.unique x u A.property X.property),
        Subtype.ext (w.unique y u B.property Y.property)⟩))
  rintro ⟨rfl,rfl⟩
  exact diff (Sym2.eq_iff.mpr (.inr
    ⟨Subtype.ext (v.unique y u A.property Y.property),
      Subtype.ext (w.unique x u B.property X.property)⟩))

/-- Sum the signed contributions of any walk avoiding a specified
dual edge. The balance at intermediate faces cancels. -/
theorem avoiding_current {X Y : Face F} (u : Triangulates p F)
    (v : OnLeft p A.val i j) (w : OnLeft p B.val j i)
    (path : (graph p F R).Walk X Y) (avoid : s(A,B) ∉ path.edges) :
    ∃ D, Current p R F X.val Y.val D ∧ D i j = 0 := by
  induction path with
  | nil => exact ⟨_,trivial_current _ _ _ _,rfl⟩
  | @cons L M N adj path ih =>
    rw [SimpleGraph.Walk.edges_cons,List.mem_cons,not_or] at avoid
    obtain ⟨a,c,x,y,m,q⟩ := adj
    obtain ⟨D,h,d⟩ := ih avoid.2
    exact ⟨_,(unit_current (A := L) (B := M) u x y m q).join h,
      by rw [other_step u v w x y avoid.1,d,add_zero]⟩

theorem bridge (hp : Function.Injective p) (u : Triangulates p F)
    (conn : ∀ x y, Relation.ReflTransGen R x y)
    (kept : ∀ ⦃x y⦄, R x y → Edge F x y) (adj : (graph p F R).Adj A B) :
    (graph p F R).IsBridge s(A,B) := by
  refine SimpleGraph.isBridge_iff_adj_and_forall_walk_mem_edges.mpr ⟨adj,?_⟩
  intro path
  by_contra avoid
  obtain ⟨i,j,v,w,m,q⟩ := adj
  obtain ⟨D,d,z⟩ := avoiding_current u v w path avoid
  have eq := (unit_current u v w m q).unique d hp u conn kept (v.edge A.property)
  rw [step_one v.ends.2.2,z] at eq
  exact one_ne_zero eq

/-- No special Delaunay property is needed once the connected primal
relation is represented among the edges of the triangulation. -/
theorem forest (hp : Function.Injective p) (u : Triangulates p F)
    (conn : ∀ x y, Relation.ReflTransGen R x y)
    (kept : ∀ ⦃x y⦄, R x y → Edge F x y) :
    (graph p F R).IsAcyclic :=
  SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr (fun _ _ => bridge hp u conn kept)

end UltrametricPotentials.Dual
