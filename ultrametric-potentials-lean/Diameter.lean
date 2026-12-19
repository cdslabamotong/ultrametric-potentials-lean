import NetPlane
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Draft 11. Positive extension for bounded diameter data
A common choice of probability coordinates works for every real normed
target. The proof needs no completeness or finite-dimensionality.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace UltrametricPotentials.Diameter
open Finset Network
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : Sites n} {b : Table n} {φ : Coordinates n}

def extend (φ : Coordinates n) (g : Fin n → E) (x : Plane) :=
  ∑ i, φ x i • g i

theorem site (h : IsExtension p b φ) (g : Fin n → E) (i : Fin n) :
    extend φ g (p i) = g i := by simp [extend,h.at_site,vertex,ite_smul]

theorem trace (h : IsExtension p b φ) (g : Fin n → E) {i j : Fin n} (el : Eligible p b i j)
    {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    extend φ g (interpolate (p i) (p j) t) = (1-t) • g i + t • g j := by
  simp [extend,h.on_segment i j el t t0 t1,vertex,add_smul,sum_add_distrib,ite_smul]

theorem estimate (g : Fin n → E) (z : Fin n → ℝ) (hz : ∑ i, z i = 0)
    (d : ℝ) (hg : ∀ i j, ‖g i - g j‖ ≤ d) :
    ‖∑ i, z i • g i‖ ≤ d / 2 * ∑ i, |z i| := by
  by_cases van : ∀ i, z i = 0
  · simp [van]
  push_neg at van
  obtain ⟨i,ne⟩ := van
  let s := (∑ k, |z k|)/2
  have pos : 0 < s := half_pos (sum_pos' (fun k _ => abs_nonneg (z k))
    ⟨i,mem_univ _,abs_pos.mpr ne⟩)
  let a := fun i => (|z i| + z i)/2
  let c := fun i => (|z i| - z i)/2
  have ha (i) : 0 ≤ a i := div_nonneg (by linarith only [neg_le_abs (z i)]) (by norm_num)
  have hc (i) : 0 ≤ c i := div_nonneg (sub_nonneg.mpr (le_abs_self _)) (by norm_num)
  have sa : ∑ i, a i = s := by simp only [a,div_eq_mul_inv,← sum_mul,sum_add_distrib,hz,add_zero,s]
  have sc : ∑ i, c i = s := by simp only [c,div_eq_mul_inv,← sum_mul,sum_sub_distrib,hz,sub_zero,s]
  have identity : (∑ i, ∑ j, (a i * c j) • (g i - g j)) =
      s • (∑ i, z i • g i) := by
    simp only [smul_sub,sum_sub_distrib]
    rw [sum_comm (f := fun i j => (a i * c j) • g j)]
    simp only [← sum_smul, ← mul_sum, ← sum_mul, sa, sc, smul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sub_smul,smul_smul]
    congr 1
    unfold a c
    ring
  apply le_of_mul_le_mul_left _ pos
  rw [← Real.norm_of_nonneg pos.le,← norm_smul,← identity]
  calc
    _ ≤ ∑ i, ∑ j, a i * c j * d := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_))
      have nn := mul_nonneg (ha i) (hc j)
      rw [norm_smul,Real.norm_of_nonneg nn]
      exact mul_le_mul_of_nonneg_left (hg _ _) nn
    _ = _ := by
      simp only [← sum_mul,← mul_sum,sc,sa,Real.norm_of_nonneg pos.le]
      unfold s
      ring

theorem bounded (hn : 2 ≤ n) (hp : Function.Injective p) (hb : IsBottleneck p b)
    (h : IsExtension p b φ) (g : Fin n → E)
    (diam : ∀ i j k l, k ≠ l → ‖g i - g j‖ ≤ euclidean (p k) (p l)) (x y : Plane) :
    ‖extend φ g x - extend φ g y‖ ≤ K * euclidean x y := by
  obtain ⟨k,l,ne,eq⟩ := (separation_min hn b).1
  have sep (i j : Fin n) : ‖g i - g j‖ ≤ separation b := by
    rw [← eq]
    have aux : ∀ a, Reach p (b k l ^ 2) k a → a = k ∨ ‖g i - g j‖ ≤ b k l := by
      intro a path
      induction path with
      | refl => exact Or.inl rfl
      | @tail v w _ step ih =>
        by_cases e : v = w
        · rwa [← e]
        have es := euclidean_spec (p v) (p w)
        exact Or.inr ((diam i j v w e).trans
          ((sq_le_sq₀ es.1 (hb.nonneg k l)).mp (es.2.le.trans step)))
    exact (aux l (hb.attained k l)).resolve_left (Ne.symm ne)
  have hz := difference_zero_sum h.sum_one x y
  have lim := (estimate g (φ x - φ y) hz _ sep).trans
    ((cutNorm_lower hn (hb.toUltra hp) hz).trans
      (((simultaneous_iff_norm hn b φ K).mp h.ordinary_cut) x y))
  simpa only [Pi.sub_apply,sub_smul,sum_sub_distrib,extend] using lim

#print axioms site
#print axioms trace
#print axioms bounded
end UltrametricPotentials.Diameter
