import Equation21

/-!
# Why the hypothesis on total mass matters

With exactly two labels, assigning mass one to each makes every cut pairing
zero, while the singleton score is positive. This tests the distinction
between the full vector space and the zero-sum hyperplane.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials
open Finset

theorem two_label_check {b : Table 2} (u : PositiveUltra b) :
    cutNorm b (fun _ => 1) = 0 ∧
    0 < (1 / 2 : ℝ) * maxScore b (fun _ => 1) := by
  have hn : 2 ≤ (2 : ℕ) := le_rfl
  constructor
  · obtain ⟨D, e⟩ := (cutNorm_max hn b (fun _ => 1)).1
    obtain ⟨i, hi⟩ := D.inside
    obtain ⟨j, hj⟩ := D.outside
    have hout := mem_compl.mp hj
    have ne : i ≠ j := fun eq => hout (eq ▸ hi)
    have all (k : Fin 2) : k = i ∨ k = j := by omega
    have two : (univ : Finset (Fin 2)) = {i, j} := by
      ext k
      simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      exact all k
    obtain ⟨a, ha, ea⟩ := nearest_mem b i D.outside
    obtain ⟨d, hd, ed⟩ := nearest_mem b j D.inside
    have aj := (all a).resolve_left (fun eq => (mem_compl.mp ha) (eq.symm ▸ hi))
    have di := (all d).resolve_right (fun eq => hout (eq ▸ hd))
    subst a
    subst d
    change |pairing (signed b D) (fun _ => 1)| = _ at e
    rw [← e, pairing, two, sum_pair ne, signed_in b hi, signed_out b hout, ← ea, ← ed,
        u.symm j i, mul_one, mul_one, neg_div, add_neg_cancel, abs_zero]
  · have hp := singles_partition hn u
    have pos : 0 < score b (fun _ => 1) (singles 2) := by
      rw [score, singles, sum_image]
      · apply sum_pos _ ⟨0, mem_univ _⟩
        intro i _
        rw [mass, sum_singleton, abs_one, mul_one]
        exact (u.singleton i).weight_pos u (singleton_outside hn i)
      · exact fun _ _ _ _ he => singleton_inj.mp he
    exact mul_pos (by norm_num) (pos.trans_le (hp.le_maxScore hn u _))

end UltrametricPotentials
