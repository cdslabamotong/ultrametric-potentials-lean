import SquareExtension
import SectionSeven

/-! Draft 22, Proposition 6.2 and Corollary 7.2.
The minimum constant is for the specified field. Apply it to the contact
inequality for the actual sites, keeping the square in its original scale. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials

namespace SquareMixture
open EligibleExamples

/-- Exact global Lipschitz constants in both metrics, for this particular map. -/
theorem exact_square {b : Table 4} (hb : IsBottleneck square b) :
    IsExtension square b field ∧
    (∀ i, field (1/2,1/2) i = 1/4) ∧
    (∀ x y, Transport.W1 b (field x) (field y) = cutNorm b (field x - field y)) ∧
    IsLeast {C : ℝ | ∀ x y, cutNorm b (field x - field y) ≤ C * euclidean x y}
      (Real.sqrt 5 / 2) ∧
    IsLeast {C : ℝ | ∀ x y, Transport.W1 b (field x) (field y) ≤ C * euclidean x y}
      (Real.sqrt 5 / 2) := by
  obtain ⟨ext,ctr,lip⟩ := extension hb
  have prob (x : Plane) : Transport.Probability (field x) := ⟨ext.nonneg x,ext.sum_one x⟩
  have agree (x y : Plane) : Transport.W1 b (field x) (field y) =
      cutNorm b (field x - field y) :=
    (Transport.W1_equidistant (by decide) (hb.toUltra square_inj)
      (prob x) (prob y) (bottlenecks hb)).1
  have least : IsLeast {C : ℝ | ∀ x y, cutNorm b (field x - field y) ≤ C * euclidean x y}
      (Real.sqrt 5 / 2) := by
    refine ⟨lip,?_⟩
    intro C h
    obtain ⟨pos,eq⟩ := attained hb
    exact le_of_mul_le_mul_right (eq.ge.trans (h _ _)) pos
  exact ⟨ext,ctr,agree,least,by simpa only [agree] using least⟩

end SquareMixture

namespace Network
open Finset EligibleExamples

/-- The network implication uses only the site values, probability weights
and the actual cut-norm estimate. No trace hypothesis is needed here. -/
theorem field_network_bound {n : ℕ} {p : Sites n} {b : Table n} {φ : Coordinates n}
    {C : ℝ} (hn : 2 ≤ n) (hp : Function.Injective p) (hb : IsBottleneck p b)
    (nn : ∀ x i, 0 ≤ φ x i) (total : ∀ x, ∑ i, φ x i = 1)
    (sites : ∀ i k, φ (p i) k = vertex i k) (pos : 0 < C)
    (lip : ∀ x y, cutNorm b (φ x - φ y) ≤ C * euclidean x y) :
    M p / C ≤ S p := by
  let d : Plane → Plane → ℝ := fun x y => C / K * euclidean x y
  have cancel : K * (C / K) = C := by rw [mul_div_assoc',mul_comm K C,mul_div_cancel_right₀ _ Kpos.ne']
  have sym : ∀ x y, d x y = d y x := fun x y => congrArg _ (e_symm x y)
  have nonneg : ∀ x y, 0 ≤ d x y :=
    fun x y => mul_nonneg (div_nonneg pos.le Kpos.le) (e_nonneg x y)
  have law : Law d (M p) (mix b id φ) := by
    rw [M,plane_mst hp hb (by omega)]
    apply norm_law hn (hb.toUltra hp) (hb.toUltra hp) (fun _ _ => le_rfl) nonneg nn total
    intro x y
    unfold d
    rw [← mul_assoc,cancel]
    exact lip x y
  apply steiner_lower
  intro E sp
  have m := contact law sym nonneg univ ⟨⟨0,by omega⟩,mem_univ _⟩ p
    (fun i => {i}) (singleton_cover n) E sp
  have zero (i : Fin n) : mix b id φ {i} (p i) = 0 :=
    (mix_vertex b id (funext (sites i)) {i}).trans (zero_inside b i)
  have scale : length d E = C / K * length euclidean E := by
    simp only [length,d,mul_sum]
  simp only [zero,sum_const_zero,add_zero,scale,← mul_assoc,cancel] at m
  exact (div_le_iff₀ pos).mpr (by rwa [mul_comm])

theorem square_mst : M square = 3 := by
  obtain ⟨b,hb⟩ := exists_bottleneck square
  have step (A : Group 4) (i : Fin 4) (h : (0 : Fin 4) ∈ A) (hi : i ∉ A) :
      heightSum b (insert i A) = heightSum b A + 1 := by
    have one (j : Fin 4) (m : j ∈ A) : b j i = 1 :=
      SquareMixture.bottlenecks hb j i (fun e => hi (e ▸ m))
    rw [height_insert (hb.toUltra square_inj) h
      (show ∀ k ∈ A, b 0 i ≤ b k i from fun k m => by rw [one _ h,one _ m]),one _ h]
  rw [M,plane_mst square_inj hb (by decide),
    show (univ : Group 4) = {3,2,1,0} by decide,
    step {2,1,0} 3 (by decide) (by decide),step {1,0} 2 (by decide) (by decide),
    step {0} 1 (by decide) (by decide),height_one]
  norm_num

theorem square_bound : Real.sqrt 7 < 6 / Real.sqrt 5 ∧ 6 / Real.sqrt 5 ≤ S square := by
  obtain ⟨b,hb⟩ := exists_bottleneck square
  obtain ⟨ext,_,lip⟩ := SquareMixture.extension hb
  have lower := field_network_bound (by decide) square_inj hb ext.nonneg ext.sum_one
    ext.at_site (by positivity) lip
  rw [square_mst,show (3:ℝ) / (Real.sqrt 5 / 2) = 6 / Real.sqrt 5 by ring] at lower
  refine ⟨?_,lower⟩
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  norm_num

end Network
end UltrametricPotentials
