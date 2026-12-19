import TransportTraces

/-! An exact strict comparison on the very same three-site family. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Transport
open TraceObstruction Finset
variable {a : ℝ}

def mixture (a : ℝ) : Weights 3 := fun k => (1-a)*vertex 1 k + a*vertex 0 k

theorem mixture_prob (ha : 0 < a) (ha1 : a < 1) : Probability (mixture a) := by
  refine ⟨fun i => add_nonneg
    (mul_nonneg (sub_nonneg.mpr ha1.le) ((vertex_probability 1).1 i))
    (mul_nonneg ha.le ((vertex_probability 0).1 i)), ?_⟩
  unfold mixture
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, (vertex_probability _).2, (vertex_probability _).2]
  ring

theorem mix_cost (ha : 0 < a) (ha1 : a < 1) :
    W1 (length a) (vertex 2) (mixture a) = a * (2-a) := by
  rw [W1_from_vertex _ _ (mixture_prob ha ha1)]
  simp [mixture, mul_add, sum_add_distrib, vertex, length, show (2:Fin 3) ≠ 1 by decide,
    show (2:Fin 3) ≠ 0 by decide]
  ring

theorem mix_pair (a : ℝ) (g : Weights 3) :
    pairing g (vertex 2 - mixture a) = (1-a)*(g 2 - g 1) + a*(g 2 - g 0) := by
  simp [pairing, mixture, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, vertex]
  ring

theorem mix_upper (ha : 0 < a) (ha1 : a < 1) (D : Cut 3) :
    |pairing (signed (length a) D) (vertex 2 - mixture a)| ≤ a*(3-a)/2 := by
  let g := signed (length a) D
  have u := ultra ha ha1
  have comp : Compatible (length a) g := signed_compatible u D
  have L21 : length a 2 1 = a := by simp [length, show (2:Fin 3) ≠ 1 by decide]
  have L20 : length a 2 0 = 1 := by simp [length]
  change |pairing g _| ≤ _
  rw [mix_pair]
  by_cases eq : g 2 = g 1
  · have v := comp.diff_le u 2 0
    rw [L20] at v
    rw [← eq, sub_self, mul_zero, zero_add, abs_mul, abs_of_pos ha]
    apply (mul_le_mul_of_nonneg_left v ha.le).trans
    nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr ha1.le)]
  have m := (comp.caps eq).1
  have s := comp.diff_le u 2 1
  rw [L21] at m s
  have t : |g 2 - g 0| ≤ (1+a)/2 := by
    by_cases e : g 2 = g 0
    · rw [e, sub_self, abs_zero]
      linarith
    have l := (comp.caps e).2
    rw [L20] at l
    linarith only [l, m, abs_sub (g 2) (g 0)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos (sub_pos.mpr ha1)]
  refine (add_le_add (mul_le_mul_of_nonneg_left s (sub_nonneg.mpr ha1.le))
    (mul_le_mul_of_nonneg_left t ha.le)).trans_eq ?_
  ring

def wCut : Cut 3 := ⟨{2}, by decide, by decide⟩

theorem mix_attains (ha1 : a < 1) :
    pairing (signed (length a) wCut) (vertex 2 - mixture a) = a*(3-a)/2 := by
  have e : ({2} : Finset (Fin 3))ᶜ = {0, 1} := by decide
  rw [mix_pair]
  simp [signed, wCut, e, length, show (2:Fin 3) ≠ 1 by decide, show (1:Fin 3) ≠ 2 by decide,
    min'_insert, min_eq_right ha1.le, min_eq_left ha1.le]
  ring

theorem mix_cut (ha : 0 < a) (ha1 : a < 1) :
    cutNorm (length a) (vertex 2 - mixture a) = a*(3-a)/2 := by
  apply le_antisymm
  · obtain ⟨D, h⟩ := (cutNorm_max (by decide : 2 ≤ 3) (length a) (vertex 2 - mixture a)).1
    rw [← h]
    exact mix_upper ha ha1 D
  · rw [← mix_attains ha1]
    exact (le_abs_self _).trans (le_cutNorm (by decide) _ _ _)

theorem strict_gap (ha : 0 < a) (ha1 : a < 1) :
    W1 (length a) (vertex 2) (mixture a) - cutNorm (length a) (vertex 2 - mixture a) =
      a*(1-a)/2 ∧
    cutNorm (length a) (vertex 2 - mixture a) < W1 (length a) (vertex 2) (mixture a) := by
  rw [mix_cost ha ha1, mix_cut ha ha1]
  constructor
  · ring
  · nlinarith only [mul_pos ha (sub_pos.mpr ha1)]

theorem half_values :
    cutNorm (length (1/2)) (vertex 2 - mixture (1/2)) = 5/8 ∧
    W1 (length (1/2)) (vertex 2) (mixture (1/2)) = 3/4 := by
  rw [mix_cut (by norm_num) (by norm_num), mix_cost (by norm_num) (by norm_num)]
  norm_num

end UltrametricPotentials.Transport
