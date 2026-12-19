import WinnerRoute

/-!
# Transferring the actual quotient solution through the reduction

Relate the intrinsic solution to the recursive disk with occurrence
indices as symbols. This works for both weak and strict orientations,
including zero-length sides and the directed closing side.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset Filter Topology
open scoped Classical

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {X : Model n}
  {w cap : Moments.Table} {z : Presentation n}

variable {Y : Type*} [MetricSpace Y] {K : ℝ} {J : Interpolation Y}
  {v : Fin (n+1) → Y} {u : Fin (n+1) → Fin (n+1) → ℝ}
  {A : Arm (Fin (n+1))}

theorem rim_incidence (T : Pattern n) (s : RimSide n i j) :
    i ≤ n ∧ j ≤ n ∧ i ≠ j ∧ ∃ I ∈ T.faces, i ∈ I ∧ j ∈ I := by
  rcases s with ⟨rfl,h⟩ | ⟨rfl,rfl⟩
  · exact ⟨by omega,h,by omega,T.boundary.successive _ h⟩
  obtain ⟨I,m,a,b⟩ := T.split.base T.size
  exact ⟨le_rfl,Nat.zero_le _,T.boundary.size.ne',I,m,b,a⟩

theorem solution_to_outer (code : Code (index n) 0 n T.faces A)
    (h : Solution T p v u K J) :
    Solves (place p) K (TightRule (place p) v u J.test) (outer (index n) n A) := by
  obtain ⟨g,lip,mark,side⟩ := h
  let F := g ∘ projection T.boundary p
  have localMap : Local (place p ∘ index n) n K T.faces F := by
    unfold Local
    rw [trunc_position]
    intro I m x hx y hy
    unfold F
    rw [Function.comp_apply, Function.comp_apply, projected _ _ ⟨I,m,hx⟩, projected _ _ ⟨I,m,hy⟩]
    apply (lip _ _).trans
    rw [T.boundary.face_distance p m _ _ hx hy]
  have edge (i j : ℕ) (s : RimSide n i j) :
      Reduce.Trace (index n) (place p ∘ index n) n (TightRule (place p) v u J.test) F i j := by
    obtain ⟨hi,hj,ne,I,m,a,b⟩ := rim_incidence T s
    obtain ⟨f,ends,writes⟩ := trace_ends localMap m a b ne hi hj (mark i hi) (mark j hj)
    refine ⟨f,⟨ends,?_⟩,writes⟩
    intro _ eq t ht
    rw [at_index hi,at_index hj] at eq
    have e := side i j s ((rim_distance T p s).trans eq) t ht
    have r := writes _ (edge_point ne ht)
    rw [on_edge hi hj] at r
    exact r.symm.trans e
  exact (outer_iff code).mpr ⟨F,localMap,fun i hi => edge _ _ (.inl ⟨rfl,hi⟩),
    edge n 0 (.inr ⟨rfl,rfl⟩)⟩

theorem outer_to_solution (code : Code (index n) 0 n T.faces A) (hk : 0 ≤ K)
    (h : Solves (place p) K (TightRule (place p) v u J.test) (outer (index n) n A)) :
    Solution T p v u K J := by
  obtain ⟨F,hF⟩ := (outer_iff code).mp h
  have m := hF.1
  unfold Local at m
  rw [trunc_position] at m
  obtain ⟨g,lip,eq⟩ := Local.descend m hk T.boundary
  have rewrite (x : Node) (hx : x ∈ domain T.faces) :
      g (projection T.boundary p x) = F x := by
    rw [projected _ _ hx]
    exact eq ⟨x,hx⟩
  refine ⟨g,lip,fun _ hi => (rewrite _ (T.boundary.corner_in hi)).trans
    (hF.mark (tight_anchor _ _ _ _) hi),?_⟩
  intro i j s tight t ht
  obtain ⟨hi,hj,ne,_⟩ := rim_incidence T s
  have tr : Reduce.Trace (index n) (place p ∘ index n) n
      (TightRule (place p) v u J.test) F i j := by
    rcases s with ⟨rfl,le⟩ | ⟨rfl,rfl⟩
    · exact hF.2.1 i le
    exact hF.2.2
  rw [rewrite _ (rim_in_domain T s ht)]
  apply trace_value J (follows_trace tr hi hj ne) _ ht
  rw [at_index hi,at_index hj,← rim_distance T p s,tight]

theorem route_solution_iff {H : Pattern n} {B : Arm (Fin (n+1))}
    (old : Code (index n) 0 n T.faces A) (new : Code (index n) 0 n H.faces B)
    (path : Route (place p) (outer (index n) n A) (outer (index n) n B))
    (hk : 0 ≤ K) :
    Solution T p v u K J ↔ Solution H p v u K J :=
  ⟨fun h => outer_to_solution new hk (path.preserve.mp (solution_to_outer old h)),
   fun h => outer_to_solution old hk (path.preserve.mpr (solution_to_outer new h))⟩

end UltrametricPotentials.Moments.Flip
