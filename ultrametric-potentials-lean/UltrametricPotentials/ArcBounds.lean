import SubdiskIsometry
/-! Restrict an arbitrary corner table along a boundary arc and compare the intrinsic metrics. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j k l m r a b : ℕ} {M : Model n} {H : Pattern n} {p : Config}
  {A B C : Arm (Fin (n+1))} {L R : Faces} {I J : Finset ℕ}

variable {T : Pattern m} {δ cap : Moments.Table}

/-- All entries, including equal indices. This is the condition on the
distance table used by the induction hypothesis. -/
def LowerTable (M : Model n) (δ : Moments.Table) : Prop :=
  ∀ k ≤ n, ∀ l ≤ n, δ k l ≤ cornerDist M.pattern.faces n M.p k l

def alongArc (n a : ℕ) (δ : Moments.Table) : Moments.Table :=
  fun k l => δ (around n a k) (around n a l)

theorem mark_symm (M : Model n) (hk : k ≤ n) (hl : l ≤ n) :
    cornerDist M.pattern.faces n M.p k l = cornerDist M.pattern.faces n M.p l k := by
  rw [← M.dist_mark hk hl,← M.dist_mark hl hk,dist_comm]

theorem mark_self (M : Model n) (hk : k ≤ n) :
    cornerDist M.pattern.faces n M.p k k = 0 := by
  rw [← M.dist_mark hk hk,dist_self]

/-- The compact selection predicate checks strict index pairs. -/
theorem off_diagonal (ok : Within n δ cap (cornerDist M.pattern.faces n M.p))
    (sym : ∀ k ≤ n, ∀ l ≤ n, δ k l = δ l k)
    (hk : k ≤ n) (hl : l ≤ n) (ne : k ≠ l) :
    δ k l ≤ cornerDist M.pattern.faces n M.p k l := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact (ok _ _ lt hl).1
  rw [sym k hk l hl,mark_symm M hk hl]
  exact (ok _ _ gt hk).1

theorem lower_of_within (ok : Within n δ cap (cornerDist M.pattern.faces n M.p))
    (sym : ∀ k ≤ n, ∀ l ≤ n, δ k l = δ l k)
    (diag : ∀ k ≤ n, δ k k ≤ 0) : LowerTable M δ := by
  intro k hk l hl
  by_cases h : k = l
  · subst l
    rw [mark_self M hk]
    exact diag _ hk
  exact off_diagonal (M:=M) ok sym hk hl h

theorem LowerTable.diagonal (h : LowerTable M δ) (hk : k ≤ n) : δ k k ≤ 0 :=
  (h k hk k hk).trans_eq (mark_self M hk)

theorem LowerTable.within (h : LowerTable M δ) :
    Within n δ (cornerDist M.pattern.faces n M.p) (cornerDist M.pattern.faces n M.p) :=
  fun k l kl hl => ⟨h k (kl.le.trans hl) l hl, fun _ => le_rfl⟩

theorem LowerTable.transfer {N : Model n} (h : LowerTable M δ)
    (same : SameTable n (cornerDist M.pattern.faces n M.p)
      (cornerDist N.pattern.faces n N.p)) : LowerTable N δ :=
  fun k hk l hl => (h k hk l hl).trans_eq (same k hk l hl)

theorem Insertion.lower (g : Insertion M i j H) (h : LowerTable M δ) :
    LowerTable g.result δ := h.transfer g.same

theorem Insertion.within (g : Insertion M i j H)
    (ok : Within n δ cap (cornerDist M.pattern.faces n M.p)) :
    Within n δ cap (cornerDist H.faces n M.p) := g.same.transfer ok

namespace Part
variable (s : Part M a b T A)
include s

theorem bound_index (hk : k ≤ m) : around n a k ≤ n :=
  around_bound s.start (hk.trans s.smaller.le)

theorem restrict_ultra (ultra : UltraBounds n δ) : UltraBounds m (alongArc n a δ) :=
  ⟨fun _ hk _ hl => ultra.1 _ (s.bound_index hk) _ (s.bound_index hl),
   fun _ hk _ hl _ hr => ultra.2 _ (s.bound_index hk) _ (s.bound_index hl) _ (s.bound_index hr)⟩

theorem comparison (h : LowerTable M δ) (hk : k ≤ m) (hl : l ≤ m) :
    alongArc n a δ k l ≤ cornerDist M.pattern.faces n M.p (around n a k) (around n a l) ∧
    cornerDist M.pattern.faces n M.p (around n a k) (around n a l) ≤
      cornerDist T.faces m (place M.p ∘ visit n a) k l :=
  ⟨h _ (s.bound_index hk) _ (s.bound_index hl),s.corner_le hk hl⟩

theorem lower (h : LowerTable M δ) : LowerTable s.child (alongArc n a δ) := by
  intro k hk l hl
  exact (s.comparison h hk hl).1.trans (s.comparison h hk hl).2

/-- The hypothesis on the smaller disk in Reduce.MetricCases, with the
same original symbols and without a distinct-label assumption. -/
theorem lower_symbols {u : Fin (n+1) → Fin (n+1) → ℝ}
    (h : ∀ x y, u x y ≤ cornerDist M.pattern.faces n M.p x.val y.val)
    (hk : k ≤ m) (hl : l ≤ m) :
    u (visit n a k) (visit n a l) ≤ cornerDist T.faces m (place M.p ∘ visit n a) k l := by
  have z := h (visit n a k) (visit n a l)
  rw [visit_val s.start (hk.trans s.smaller.le),visit_val s.start (hl.trans s.smaller.le)] at z
  exact z.trans (s.corner_le hk hl)

theorem local_tight_iff (iso : Isometry s.embed) (hk : k ≤ m) (hl : l ≤ m) :
    cornerDist T.faces m (place M.p ∘ visit n a) k l = alongArc n a δ k l ↔
    cornerDist M.pattern.faces n M.p (around n a k) (around n a l) =
      δ (around n a k) (around n a l) := by
  rw [s.corner_eq iso hk hl]
  rfl

theorem arc_ends : around n a 0 = a ∧ around n a m = b := by
  refine ⟨by simp [around,s.start],?_⟩
  rw [← visit_val s.start s.smaller.le,s.last]
  exact min_eq_left s.stop

end Part

end UltrametricPotentials.Moments.Flip
