import PastedMap
/-! Each original directed side is a chain side on a unique arc. Preserve its parametrization and prescribed trace. -/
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

/-- A local side exists with the required two original indices in this order. -/
def OnChain (n a m k l : ℕ) :=
  ∃ w < m, around n a w = k ∧ around n a (w+1) = l

theorem chain_origin (ha : a ≤ n) (sm : m ≤ n)
    (h : (k,l) ∈ chainSides (Fin.val ∘ visit n a) m) : OnChain n a m k l := by
  obtain ⟨w,h,e⟩ := List.mem_map.mp h
  simp only [List.mem_range',one_mul,zero_add] at h
  obtain ⟨w,hw,rfl⟩ := h
  simp only [Function.comp_apply,visit_val ha (hw.le.trans sm),visit_val ha (le_trans hw sm),
    Prod.mk.injEq] at e
  exact ⟨w,hw,e⟩

theorem rim_mem (h : RimSide n k l) :
    (k,l) ∈ perimeter (Fin.val ∘ index n) n := by
  rcases h with ⟨rfl,hk⟩|⟨rfl,rfl⟩
  · apply List.mem_append.mpr
    refine .inl (List.mem_map.mpr ⟨k,?_,?_⟩)
    · simp only [List.mem_range',one_mul,zero_add]
      exact ⟨k,hk,rfl⟩
    simp only [Function.comp_apply,index,min_eq_left hk,min_eq_left (by omega : k ≤ n)]
  simp [perimeter,index]

theorem Division.outer_side (d : Division M i j) (h : RimSide n k l) :
    OnChain n i (j-i) k l ∨ OnChain n j (n+1-(j-i)) k l := by
  have e := (d.sides Fin.val).1.mem_iff.mp (rim_mem h)
  exact (List.mem_append.mp e).imp (chain_origin d.left.start d.left.smaller.le)
    (chain_origin d.right.start d.right.smaller.le)

theorem Part.chain_point (q : Part M a b T A) (hk : k < m) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    q.embed (q.child.put (edgePoint k (k+1) t)) =
      M.put (edgePoint (around n a k) (around n a (k+1)) t) := by
  obtain ⟨I,h,x,y⟩ := T.boundary.successive k hk
  have mem : edgePoint k (k+1) t ∈ domain T.faces :=
    ⟨I,h,enlarge (edge_point (Nat.lt_succ_self k).ne ht) (pair_subset x y)⟩
  rw [Part.embed,q.child.raw_put mem,spread_edge,q.toPiece.spread_corner hk.le,
    q.toPiece.spread_corner hk]
  rfl

/-- The first assertion is unconditional, even on a slack side. -/
def SideData (M : Model n) (v : Fin (n+1) → Y) (u : Fin (n+1) → Fin (n+1) → ℝ)
    (J : Interpolation Y) (F : M.Space → Y) (k l : ℕ) : Prop :=
  F (M.mark k) = v (index n k) ∧
  (cornerDist M.pattern.faces n M.p k l = u (index n k) (index n l) →
   ∀ t ∈ Set.Icc (0:ℝ) 1, F (M.put (edgePoint k l t)) =
     J.path (v (index n k)) (v (index n l)) t)

theorem Part.chain_data (q : Part M a b T A) {f : q.child.Space → Y} {F : M.Space → Y}
    (iso : Isometry q.embed) (restrict : ∀ z, F (q.embed z) = f z)
    (h : Realizes q.child (q.values v) (q.bounds u) K J f)
    (hkl : OnChain n a m k l) : SideData M v u J F k l := by
  obtain ⟨w,hw,rfl,rfl⟩ := hkl
  constructor
  · rw [← q.mark hw.le,restrict,h.mark w hw.le,q.at_local hw.le]
    rfl
  intro tight t ht
  have localTight : cornerDist q.child.pattern.faces m q.child.p w (w+1) =
      q.bounds u (index m w) (index m (w+1)) := by
    rw [q.bound_local hw.le hw]
    exact (q.corner_eq iso hw.le hw).trans tight
  rw [← q.chain_point hw ht,restrict,h.side w _ (.inl ⟨rfl,hw⟩) localTight t ht,
    q.at_local hw.le,q.at_local hw]
  rfl

namespace Division
variable (d : Division M i j) {f : d.left.child.Space → Y} {g : d.right.child.Space → Y}
    {F : M.Space → Y}

theorem outer_data (pasted : d.Pastes f g F)
    (lf : Realizes d.left.child (d.left.values v) (d.left.bounds u) K J f)
    (rg : Realizes d.right.child (d.right.values v) (d.right.bounds u) K J g)
    (side : RimSide n k l) : SideData M v u J F k l := by
  rcases d.outer_side side with left|right
  · exact d.left.chain_data d.left_isometry pasted.1 lf left
  exact d.right.chain_data d.right_isometry pasted.2 rg right

theorem realizes_paste (pasted : d.Pastes f g F)
    (lf : Realizes d.left.child (d.left.values v) (d.left.bounds u) K J f)
    (rg : Realizes d.right.child (d.right.values v) (d.right.bounds u) K J g) :
    Realizes M v u K J F := by
  refine ⟨d.paste_lipschitz pasted lf.lip rg.lip,?_,fun _ _ h => (d.outer_data pasted lf rg h).2⟩
  intro k hk
  rcases hk.eq_or_lt with rfl|lt
  · exact (d.outer_data pasted lf rg (k:=k) (l:=0) (.inr ⟨rfl,rfl⟩)).1
  exact (d.outer_data pasted lf rg (k:=k) (l:=k+1) (.inl ⟨rfl,lt⟩)).1

end Division

end UltrametricPotentials.Moments.Flip
