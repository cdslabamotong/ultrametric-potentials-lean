import FanSixTarget

/-! Counterexample to omitting just one marked corner in the intrinsic
extension lemma. No hypothesis on the extension is made beyond agreement
on the other corners and nonexpansion. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
namespace UltrametricPotentials.Moments.FanSix
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {i j : ℕ}

theorem pair_bounds (lo : 0 < i) (lt : i < j) (hi : j ≤ 7) :
    distSq (rim i) (rim j) ≤ 4 ∧
    (j = i+1 → distSq (rim i) (rim j) = 4/9 ∧ distSq (src i) (src j) = 1) ∧
    (j = i+2 → distSq (rim i) (rim j) ≤ 16/9 ∧ distSq (src i) (src j) = 3) := by
  have a : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  have b : j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases b with rfl|rfl|rfl|rfl|rfl|rfl <;> try omega
  all_goals norm_num [rim,u,v,mix3,src,distSq]
  all_goals (repeat' apply And.intro) <;> nlinarith only [r2]

theorem increasing (lo : 0 < i) (lt : i < j) (hi : j ≤ 7) :
    dist (image i) (image j) ≤ dist (X.mark i) (X.mark j) := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [normSq lo (lt.le.trans hi) (lo.trans lt) hi]
  obtain ⟨diam,one,two⟩ := pair_bounds lo lt hi
  by_cases gap : i+3 ≤ j
  · rw [far lo gap hi]; norm_num; exact diam
  have h := chord_le (lt.le.trans hi) hi
  have q := (sq_le_sq₀ (Real.sqrt_nonneg _) dist_nonneg).mpr h
  rw [Real.sq_sqrt (distSq_nonneg _ _)] at q
  apply le_trans _ q
  rcases (show j=i+1 ∨ j=i+2 by omega) with h|h
  · rw [(one h).1,(one h).2]; norm_num
  · rw [(two h).2]
    exact (two h).1.trans (by norm_num)

theorem short (lo : 0 < i) (hi : i ≤ 7) (lo' : 0 < j) (hi' : j ≤ 7) :
    dist (image i) (image j) ≤ dist (X.mark i) (X.mark j) := by
  rcases lt_trichotomy i j with a|a|a
  · exact increasing lo a hi'
  · subst j; simp
  · rw [dist_comm, dist_comm (X.mark i)]
    exact increasing lo' a hi

def A := X.marks.erase (X.mark 0)

theorem in_A (x : X.Space) : x ∈ A ↔ ∃ k, 0 < k ∧ k ≤ 7 ∧ X.mark k = x := by
  rw [A,mem_erase,X.mem_marks]
  constructor
  · rintro ⟨ne,k,h,rfl⟩
    exact ⟨k,Nat.pos_of_ne_zero (fun e => ne (congrArg _ e)),h,rfl⟩
  · rintro ⟨k,lo,hi,rfl⟩
    exact ⟨fun e => lo.ne' (X.distinct hi (by decide) e),k,hi,rfl⟩

theorem rim_mem (lo : 0 < i) (hi : i ≤ 7) : X.mark i ∈ A :=
  (in_A _).mpr ⟨i,lo,hi,rfl⟩

def idx (x : ↥A) := ((in_A x.val).mp x.property).choose
theorem idx_spec (x : ↥A) : 0 < idx x ∧ idx x ≤ 7 ∧ X.mark (idx x) = x.val :=
  ((in_A x.val).mp x.property).choose_spec

def data (x : ↥A) := image (idx x)

theorem data_at (lo : 0 < i) (hi : i ≤ 7) :
    data ⟨X.mark i,rim_mem lo hi⟩ = image i := by
  have e := idx_spec ⟨X.mark i,rim_mem lo hi⟩
  exact congrArg image (X.distinct e.2.1 hi e.2.2)

theorem data_short (x y : ↥A) : dist (data x) (data y) ≤ dist x.val y.val := by
  obtain ⟨a,b,c⟩ := idx_spec x
  obtain ⟨d,e,f⟩ := idx_spec y
  have s := short a b d e
  rwa [c,f] at s

theorem no_extension :
    ¬ ∃ F : X.Space → Y.Space, (∀ x : ↥A, F x.val = data x) ∧
      ∀ x y, dist (F x) (F y) ≤ dist x y := by
  rintro ⟨F,ext,lip⟩
  have close (i : ℕ) (l : 0 < i) (h : i ≤ 7) : dist (F (X.mark 0)) (image i) ≤ 1 := by
    have eq : F (X.mark i) = image i := (ext ⟨_,rim_mem l h⟩).trans (data_at l h)
    simpa only [eq,radial_unit l h] using lip (X.mark 0) (X.mark i)
  exact no_center _ ⟨close 1 (by decide) (by decide),close 4 (by decide) (by decide),
    close 7 (by decide) (by decide)⟩

theorem one_corner_obstruction :
    Polygon X.dev X.marks X.faces ∧ X.mark 0 ∈ X.marks ∧
    Nonempty Y.Space ∧ IsCompact (Set.univ : Set Y.Space) ∧ Nonempty (CAT Y.Space) ∧
    ∃ g : ↥(X.marks.erase (X.mark 0)) → Y.Space,
      (∀ x y, dist (g x) (g y) ≤ dist x.val y.val) ∧
      ¬ ∃ F : X.Space → Y.Space, (∀ x, F x.val = g x) ∧
        ∀ x y, dist (F x) (F y) ≤ dist x y :=
  ⟨X.polygon,X.mark_mem (by decide),⟨Y.mark 0⟩,Y.compact,⟨Y.cat⟩,data,data_short,no_extension⟩

end UltrametricPotentials.Moments.FanSix
