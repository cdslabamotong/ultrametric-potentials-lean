import NetSubdivision
import NetSharp

/-! The two geometric infima agree for every nonempty finite terminal set. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace UltrametricPotentials.Network
open Finset
open scoped Classical
variable {n m : ℕ} {b : Table n} {i j k : Fin n} {r : ℝ}

def wireLength (T : Finset Plane) :=
  sInf {l | ∃ E : Edges, IsPreconnected (wire E) ∧
    (↑T : Set Plane) ⊆ wire E ∧ l = length euclidean E}

theorem geometric_tree {T : Finset Plane} {l : ℝ} (tr : Tree euclidean T l) :
    ∃ E : Edges, IsPreconnected (wire E) ∧ (↑T : Set Plane) ⊆ wire E ∧
      length euclidean E ≤ l := by
  have connected (a c : Plane) : IsPreconnected (bar (a,c)) :=
    (convex_segment a c).isPreconnected
  induction tr with
  | one x =>
    have eq : wire {(x,x)} = bar (x,x) := by simp [wire]
    refine ⟨{(x,x)},eq.symm ▸ connected x x,?_,?_⟩
    · rw [eq]
      intro a ha
      rw [show a = x from mem_singleton.mp ha]
      exact left_mem_segment _ _ _
    have e := (euclidean_spec x x).2
    simp [distSq] at e
    simp [length,e]
  | @grow A l x y _ m _ ih =>
    obtain ⟨F,c,s,h⟩ := ih
    let e := (x,y)
    have eq : wire (F ∪ {e}) = wire F ∪ bar e := by
      ext z
      simp [wire,or_and_right,exists_or]
      exact or_comm
    refine ⟨F ∪ {e},?_,?_,(union_cost _ _).trans (add_le_add h (by simp [length,e]))⟩
    · rw [eq]
      exact c.union x (s m) (left_mem_segment _ _ _) (connected x y)
    rw [eq]
    intro z hz
    rcases mem_insert.mp hz with rfl|a
    · exact Or.inr (right_mem_segment _ _ _)
    exact Or.inl (s a)

theorem geometric_eq (T : Finset Plane) (ne : T.Nonempty) :
    wireLength T = steiner euclidean T := by
  have se := steiner_trees ne e_symm e_nonneg
  let W : Set ℝ := {l | ∃ E : Edges, IsPreconnected (wire E) ∧
    (↑T : Set Plane) ⊆ wire E ∧ l = length euclidean E}
  have low : BddBelow W := by
    refine ⟨0,?_⟩
    rintro _ ⟨E,_,_,rfl⟩
    exact sum_nonneg fun _ _ => e_nonneg _ _
  have sp : Spans T (T ×ˢ T) :=
    paths_iff.mpr (fun _ hx _ hy => .single (.inl (mem_product.mpr ⟨hx,hy⟩)))
  obtain ⟨U,l,sub,t,_⟩ := sp.prune ne e_symm e_nonneg
  apply le_antisymm
  · rw [se]
    refine le_csInf (show {a | ∃ V, T ⊆ V ∧ Tree euclidean V a}.Nonempty from ⟨l,U,sub,t⟩) ?_
    rintro w ⟨V,h,q⟩
    obtain ⟨E,c,s,a⟩ := geometric_tree q
    exact (csInf_le low (show length euclidean E ∈ W from ⟨E,c,(fun _ m => s (h m)),rfl⟩)).trans a
  obtain ⟨E,c,s,_⟩ := geometric_tree t
  refine le_csInf (show W.Nonempty from ⟨_,E,c,(fun _ m => s (sub m)),rfl⟩) ?_
  rintro w ⟨D,cd,sd,rfl⟩
  obtain ⟨F,h,g⟩ := distribute D T cd sd
  have lo : BddBelow {a | ∃ F, Spans T F ∧ a = length euclidean F} := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,_,rfl⟩
    exact sum_nonneg fun _ _ => e_nonneg _ _
  exact (csInf_le lo ⟨F,h,rfl⟩).trans g

theorem geometric_gp (hn : 2 ≤ n) (p : Sites n) (hp : Function.Injective p) :
    Real.sqrt 3 / 2 * M p ≤ wireLength (univ.image p) := by
  rw [geometric_eq _ (Nonempty.image ⟨⟨0,by omega⟩,mem_univ _⟩ _)]
  exact gilbert_pollak hn p hp

end UltrametricPotentials.Network
