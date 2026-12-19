import ArcBounds
/-! The original upper caps follow the original outer sides. The cut edge receives its known tight length. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j k l m r a b : ℕ} {M : Model n} {H : Pattern n} {p : Config}
  {A B C : Arm (Fin (n+1))} {L R : Faces} {I J : Finset ℕ}

variable {T : Pattern m} {δ cap : Moments.Table}

/-- Only entries at increasing boundary pairs are used by Within. The new
closing edge may never have had a cap in the parent. -/
def arcCaps (n a m : ℕ) (δ cap : Moments.Table) : Moments.Table :=
  fun k l => if k = 0 ∧ l = m then alongArc n a δ 0 m
    else cap (min (around n a k) (around n a l)) (max (around n a k) (around n a l))

theorem next_on_rim (ha : a ≤ n) (hk : k < n) :
    RimSide n (around n a k) (around n a (k+1)) := by
  unfold RimSide around
  split_ifs <;> omega

theorem cap_on_rim (old : Within n δ cap (cornerDist M.pattern.faces n M.p))
    (h : RimSide n k l) :
    cornerDist M.pattern.faces n M.p k l ≤ cap (min k l) (max k l) := by
  rcases h with ⟨rfl,le⟩|⟨rfl,rfl⟩
  · rw [min_eq_left (Nat.le_succ _),max_eq_right (Nat.le_succ _)]
    exact (old _ _ (Nat.lt_succ_self _) le).2 (.inl rfl)
  rw [min_eq_right (Nat.zero_le _),max_eq_left (Nat.zero_le _),
    mark_symm M le_rfl (Nat.zero_le _)]
  exact (old _ _ M.pattern.boundary.size le_rfl).2 (.inr ⟨rfl,rfl⟩)

namespace Part
variable (s : Part M a b T A)
include s

theorem strict_lower (old : Within n δ cap (cornerDist M.pattern.faces n M.p))
    (sym : ∀ u ≤ n, ∀ v ≤ n, δ u v = δ v u)
    (lt : k < l) (le : l ≤ m) :
    alongArc n a δ k l ≤ cornerDist T.faces m (place M.p ∘ visit n a) k l := by
  have hk := lt.le.trans le
  have ne : around n a k ≠ around n a l :=
    fun e => lt.ne (s.toPiece.inject (mem_vertices.mpr hk) (mem_vertices.mpr le) e)
  exact (off_diagonal (M:=M) old sym (s.bound_index hk) (s.bound_index le) ne).trans
    (s.corner_le hk le)

theorem rim_identity (iso : Isometry s.embed) (lt : k < m) :
    RimSide n (around n a k) (around n a (k+1)) ∧
    cornerDist T.faces m (place M.p ∘ visit n a) k (k+1) =
      cornerDist M.pattern.faces n M.p (around n a k) (around n a (k+1)) :=
  ⟨next_on_rim s.start (lt.trans s.smaller),s.corner_eq iso lt.le lt⟩

theorem original_cap (iso : Isometry s.embed)
    (old : Within n δ cap (cornerDist M.pattern.faces n M.p)) (lt : k < m) :
    cornerDist T.faces m (place M.p ∘ visit n a) k (k+1) ≤
      cap (min (around n a k) (around n a (k+1))) (max (around n a k) (around n a (k+1))) := by
  obtain ⟨h,e⟩ := s.rim_identity iso lt
  exact e.trans_le (cap_on_rim (M:=M) old h)

theorem new_cap (tight : length (M.p a) (M.p b) = δ a b) :
    cornerDist T.faces m (place M.p ∘ visit n a) 0 m = arcCaps n a m δ cap 0 m := by
  rw [s.base_length,tight,arcCaps,if_pos ⟨rfl,rfl⟩,alongArc,s.arc_ends.1,s.arc_ends.2]

/-- The compact-selection convention is inherited for both pieces, including
the reversed copy of the new edge and the wraparound side n to 0. -/
theorem admissible (iso : Isometry s.embed)
    (old : Within n δ cap (cornerDist M.pattern.faces n M.p))
    (sym : ∀ u ≤ n, ∀ v ≤ n, δ u v = δ v u)
    (tight : length (M.p a) (M.p b) = δ a b) :
    Admissible T (alongArc n a δ) (arcCaps n a m δ cap) (place M.p ∘ visit n a) := by
  refine ⟨s.positive.weak,?_⟩
  intro k l kl le
  refine ⟨s.strict_lower old sym kl le,?_⟩
  rintro (rfl|⟨rfl,rfl⟩)
  · have h : ¬ (k = 0 ∧ k+1 = m) := by have := T.size; omega
    rw [arcCaps,if_neg h]
    exact s.original_cap iso old le
  exact (s.new_cap tight).le

theorem closing_tight (sym : δ a b = δ b a)
    (tight : length (M.p a) (M.p b) = δ a b) :
    cornerDist T.faces m (place M.p ∘ visit n a) m 0 = alongArc n a δ m 0 := by
  rw [s.closing_length,tight,alongArc,s.arc_ends.1,s.arc_ends.2,sym]

end Part

end UltrametricPotentials.Moments.Flip
