import CoordinateGluing
/-! Construct actual test maps by extending binary data into the unit interval. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j k l m r a b : ℕ} {M : Model n} {H : Pattern n} {p : Config}
  {A B C : Arm (Fin (n+1))} {L R : Faces} {I J : Finset ℕ}
namespace TwoLabel
variable {lab : Fin (n+1) → Fin 2}

def unitLabels : LabelMetric 2 where
  table i j := if i=j then 0 else 1
  size := le_rfl
  ultra := by
    constructor
    · intro i; simp
    · intro i j e; simp [e]
    · intro i j; simp [eq_comm]
    intro i j k
    by_cases e : i = j
    · subst i; exact le_max_right _ _
    rw [if_neg e]
    apply le_max_of_le_left
    split <;> norm_num

def bit (i : Fin 2) : ℝ := if i=0 then 0 else 1

theorem interval (i : Fin 2) : bit i ∈ Set.Icc (0:ℝ) 1 := by
  unfold bit; split <;> simp

theorem span (i j : Fin 2) : |bit i - bit j| = unitLabels.table i j := by
  have ab (x : Fin 2) : x = 0 ∨ x = 1 := by omega
  rcases ab i with rfl|rfl <;> rcases ab j with rfl|rfl <;> norm_num [bit,unitLabels]

/-- The finite McShane formula, clipped at one. -/
theorem extend (M : Model n) (lab : Fin (n+1) → Fin 2)
    (lower : ∀ x y, costs unitLabels lab x y ≤ cornerDist M.pattern.faces n M.p x.val y.val) :
    ∃ r : M.Space → ℝ, (∀ x, r x ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ x y, |r x - r y| ≤ dist x y) ∧
      ∀ k ≤ n, r (M.mark k) = bit (lab (index n k)) := by
  let e := fun (x : M.Space) (a : Fin (n+1)) => bit (lab a) + dist x (M.mark a.val)
  have least (x : M.Space) : ∃ a, ∀ b, e x a ≤ e x b := by
    obtain ⟨a,_,h⟩ := univ.exists_min_image (e x) univ_nonempty
    exact ⟨a,fun b => h _ (mem_univ b)⟩
  choose a ha using least
  let r := fun x => min 1 (e x (a x))
  have le (x y : M.Space) : r x - r y ≤ dist x y := by
    rw [sub_le_iff_le_add]
    have leastxy := ha x (a y)
    have tri := dist_triangle x y (M.mark (a y).val)
    unfold r
    rcases le_total 1 (e y (a y)) with h|h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left dist_nonneg)
    rw [min_eq_right h]
    apply (min_le_right _ _).trans
    apply leastxy.trans
    unfold e
    linarith only [tri]
  refine ⟨r,fun x => ⟨le_min zero_le_one (add_nonneg (interval _).1 dist_nonneg),
    min_le_left _ _⟩,?_,?_⟩
  · intro x y
    exact abs_sub_le_iff.mpr ⟨le x y,(le y x).trans_eq (dist_comm y x)⟩
  intro k hk
  have val : (index n k).val = k := min_eq_left hk
  apply le_antisymm
  · apply (min_le_right _ _).trans
    apply (ha _ (index n k)).trans
    simp only [e,val,dist_self,add_zero,le_refl]
  apply le_min (interval _).2
  let b := a (M.mark k)
  have bd := lower (index n k) b
  unfold costs at bd
  rw [val,← M.dist_mark hk (Nat.le_of_lt_succ b.isLt),← span] at bd
  change bit (lab (index n k)) ≤ bit (lab b) + dist (M.mark k) (M.mark b.val)
  linarith only [(le_abs_self _).trans bd]

end TwoLabel

end UltrametricPotentials.Moments.Flip
