import NetCharges
import NetTrees
import Mathlib.Data.Real.Sqrt
/-! A single field witnesses all contact inequalities, even with unplaced labels. -/

set_option autoImplicit false
set_option maxHeartbeats 200000
noncomputable section
namespace UltrametricPotentials.Network
open Finset
open scoped Classical
variable {n m : ℕ} {b : Table n} {i j k : Fin n} {r : ℝ}

variable {X : Type*} {d : X → X → ℝ} {H : ℝ} {P : Group n → X → ℝ}

def K : ℝ := 2 / Real.sqrt 3
theorem Kpos : 0 < K := div_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num))

theorem normalize {a L : ℝ} (h : a ≤ K * L) : Real.sqrt 3 / 2 * a ≤ L := by
  have s : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have e : Real.sqrt 3 / 2 * K = 1 := by
    unfold K
    rw [div_mul_div_comm,mul_comm (Real.sqrt 3),div_self (mul_pos (by norm_num) s).ne']
  have v := mul_le_mul_of_nonneg_left h (div_pos s (by norm_num : (0:ℝ)<2)).le
  rwa [← mul_assoc,e,one_mul] at v

structure Law (d : X → X → ℝ) (H : ℝ) (P : Group n → X → ℝ) : Prop where
  empty : ∀ x, P ∅ x = 0
  total : ∀ x, P univ x = -H
  merge : ∀ A B x, P A x + P B x ≤ P (A ∪ B) x
  step : ∀ A x y, P A y - P A x ≤ K * d x y

def mix (b : Table n) (ι : Fin m → Fin n) (φ : X → Weights m)
    (A : Group n) (x : X) := ∑ k, charge b A (ι k) * φ x k

variable {ι : Fin m → Fin n} {φ : X → Weights m}

theorem mix_vertex (b : Table n) (ι : Fin m → Fin n) {x : X}
    {a : Fin m} (h : φ x = vertex a) (A : Group n) :
    mix b ι φ A x = charge b A (ι a) := by simp [mix,h,vertex]

theorem mix_trace (b : Table n) (ι : Fin m → Fin n) {x : X}
    {a c : Fin m} {t : ℝ} (h : ∀ k, φ x k = (1-t)*vertex a k + t*vertex c k)
    (A : Group n) :
    mix b ι φ A x = (1-t)*charge b A (ι a) + t*charge b A (ι c) := by
  unfold mix
  simp only [h,mul_add,sum_add_distrib,vertex,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,
    if_true]
  ring

theorem mix_law (u : PositiveUltra b) (nn : ∀ x y, 0 ≤ d x y)
    (nonneg : ∀ x k, 0 ≤ φ x k) (total : ∀ x, ∑ k, φ x k = 1)
    (lip : ∀ D : Cut n, ∀ x y,
      |pairing (signed b D ∘ ι) (φ x - φ y)| ≤ K * d x y) :
    Law d (heightSum b univ) (mix b ι φ) := by
  constructor
  · intro x
    simp [mix,charge_empty]
  · intro x
    simp only [mix,charge_all u,← mul_sum,total,mul_one]
  · intro A B x
    unfold mix
    rw [← sum_add_distrib]
    exact sum_le_sum fun a _ => by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (charge_branch b A B (ι a)) (nonneg x a)
  · intro A x y
    have pos := mul_nonneg Kpos.le (nn x y)
    by_cases a : A.Nonempty
    · by_cases c : Aᶜ.Nonempty
      · let D : Cut n := ⟨A,a,c⟩
        obtain ⟨z,hz⟩ := offset u D
        have e (w : X) : mix b ι φ A w = pairing (signed b D ∘ ι) (φ w) + z := by
          change mix b ι φ D.side w = _
          simp only [mix,hz,add_mul,sum_add_distrib,← mul_sum,total,mul_one,
            pairing,Function.comp_apply]
        have l := (neg_le_abs _).trans (lip D x y)
        simp only [pairing,Pi.sub_apply,mul_sub,sum_sub_distrib] at l
        rw [e,e]
        unfold pairing
        linarith only [l]
      · have ha : A = univ := by
          exact eq_univ_of_forall fun i => by
            by_contra m
            exact c ⟨i,mem_compl.mpr m⟩
        simp only [ha,mix,charge_all u,← mul_sum,total,sub_self]
        exact pos
    · simp only [not_nonempty_iff_eq_empty.mp a,mix,charge_empty,zero_mul,sum_const_zero,sub_self]
      exact pos

theorem norm_law {c : Table m} (hm : 2 ≤ m) (v : PositiveUltra c)
    (u : PositiveUltra b) (dom : ∀ i j, b (ι i) (ι j) ≤ c i j)
    (nn : ∀ x y, 0 ≤ d x y) (nonneg : ∀ x k, 0 ≤ φ x k)
    (total : ∀ x, ∑ k, φ x k = 1)
    (lip : ∀ x y, cutNorm c (φ x - φ y) ≤ K * d x y) :
    Law d (heightSum b univ) (mix b ι φ) := by
  refine mix_law u nn nonneg total (fun D x y => ?_)
  have compat : Compatible c (signed b D ∘ ι) :=
    fun i j h => (signed_compatible u D (ι i) (ι j) h).trans (dom i j)
  exact (compatible_bound hm v compat (by simp only [Pi.sub_apply,sum_sub_distrib,total,sub_self])).trans (lip x y)

theorem Law.branch (h : Law d H P) {Y : Type*} (U : Finset Y) (B : Y → Group n) (x : X) :
    ∑ a ∈ U, P (B a) x ≤ P (U.biUnion B) x := by
  induction U using Finset.induction_on with
  | empty => simp [h.empty]
  | @insert a U o ih =>
    rw [sum_insert o,biUnion_insert]
    exact (add_le_add le_rfl ih).trans (h.merge _ _ _)

end UltrametricPotentials.Network
