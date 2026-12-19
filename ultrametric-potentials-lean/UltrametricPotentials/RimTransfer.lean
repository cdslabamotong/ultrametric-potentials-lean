import GlueDivision
/-! Transport an entire prescribed boundary function across the insertion route. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j k l m r a b : ℕ} {M : Model n} {H : Pattern n} {p : Config}
  {A B C : Arm (Fin (n+1))} {L R : Faces} {I J : Finset ℕ}
variable {Y : Type*} [MetricSpace Y] {T : Pattern m} {s : Part M a b T A}
    {v : Fin (n+1) → Y} {u : Fin (n+1) → Fin (n+1) → ℝ}
    {K t : ℝ} {J : Interpolation Y}

/-- Prescribe the full rim of a particular map, on slack sides as well. -/
def RimRule (M : Model n) (f : M.Space → Y) : Rule (Fin (n+1)) Y :=
  fun a b h => ∀ k ≤ n, ∀ l ≤ n, index n k = a → index n l = b →
    ∀ t ∈ Set.Icc (0:ℝ) 1, h (point (place M.p a) (place M.p b) t) =
      f (M.put (edgePoint k l t))

theorem chart_of_map {f : M.Space → Y} (lip : ∀ x y, dist (f x) (f y) ≤ K * dist x y) :
    ∃ F, ChartMap (index n) (place M.p ∘ index n) n K (RimRule M f) M.pattern.faces F := by
  let F := f ∘ M.put
  have localMap : Local (place M.p ∘ index n) n K M.pattern.faces F := by
    unfold Local
    rw [trunc_position]
    intro I m x hx y hy
    unfold F Model.put
    rw [Function.comp_apply,Function.comp_apply,projected _ _ ⟨I,m,hx⟩,projected _ _ ⟨I,m,hy⟩]
    apply (lip _ _).trans
    rw [M.pattern.boundary.face_distance _ m _ _ hx hy]
  have side (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) (ne : i ≠ j)
      (I) (m : I ∈ M.pattern.faces) (a : i ∈ I) (b : j ∈ I) :
      Reduce.Trace (index n) (place M.p ∘ index n) n (RimRule M f) F i j := by
    obtain ⟨h,_,w⟩ := trace_ends (p:=place M.p) (ι:=index n) (v:=fun x => F (corner x.val))
      localMap m a b ne hi hj (by simp [index,hi]) (by simp [index,hj])
    refine ⟨h,?_,w⟩
    intro k hk l hl ek el t ht
    obtain rfl := index_inj hk hi ek
    obtain rfl := index_inj hl hj el
    have z := w _ (edge_point ne ht)
    rw [on_edge hk hl] at z
    exact z.symm
  refine ⟨F,localMap,?_,?_⟩
  · intro i hi
    obtain ⟨I,m,a,b⟩ := M.pattern.boundary.successive i hi
    exact side i _ (by omega) hi (by omega) _ m a b
  obtain ⟨I,m,a,b⟩ := M.pattern.split.base M.pattern.size
  exact side n 0 le_rfl (Nat.zero_le _) M.pattern.boundary.size.ne' _ m b a

namespace Insertion
variable (g : Insertion M i j H)

def SameRim (F : M.Space → Y) (f : g.result.Space → Y) : Prop :=
  ∀ k l, RimSide n k l → ∀ t ∈ Set.Icc (0:ℝ) 1,
    F (M.put (edgePoint k l t)) = f (g.result.put (edgePoint k l t))

theorem transfer_rim {f : g.result.Space → Y} (hk : 0 ≤ K)
    (lip : ∀ x y, dist (f x) (f y) ≤ K * dist x y) :
    ∃ G : M.Space → Y, (∀ x y, dist (G x) (G y) ≤ K * dist x y) ∧ g.SameRim G f := by
  obtain ⟨F,h⟩ := (g.traces K (RimRule g.result f)).mpr (chart_of_map (M:=g.result) lip)
  have m := h.1
  unfold Local at m
  rw [trunc_position] at m
  obtain ⟨G,short,eq⟩ := Local.descend m hk M.pattern.boundary
  have rewrite (x : Node) (hx : x ∈ domain M.pattern.faces) : G (M.put x) = F x := by
    rw [Model.put,projected _ _ hx]
    exact eq ⟨x,hx⟩
  have edge (k l : ℕ) (hk : k ≤ n) (hl : l ≤ n) (ne : k ≠ l) (I)
      (m : I ∈ M.pattern.faces) (a : k ∈ I) (b : l ∈ I)
      (tr : Reduce.Trace (index n) (place M.p ∘ index n) n (RimRule g.result f) F k l) :
      ∀ t ∈ Set.Icc (0:ℝ) 1, G (M.put (edgePoint k l t)) = f (g.result.put (edgePoint k l t)) := by
    obtain ⟨h,r,w⟩ := follows_trace tr hk hl ne
    intro t ht
    exact (rewrite _ ⟨I,m,enlarge (edge_point ne ht) (pair_subset a b)⟩).trans
      ((w t ht).trans (r k hk l hl rfl rfl t ht))
  refine ⟨G,short,?_⟩
  rintro k l (⟨rfl,kl⟩|⟨rfl,rfl⟩)
  · obtain ⟨I,m,a,b⟩ := M.pattern.boundary.successive k kl
    exact edge k _ (by omega) kl (by omega) _ m a b (h.2.1 _ kl)
  obtain ⟨I,m,a,b⟩ := M.pattern.split.base M.pattern.size
  exact edge _ _ le_rfl (Nat.zero_le _) M.pattern.boundary.size.ne' _ m b a h.2.2

end Insertion

end UltrametricPotentials.Moments.Flip
