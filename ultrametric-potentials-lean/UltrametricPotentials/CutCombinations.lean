import PositiveOperator

/-! The lifted real absolutely convex hull is the convex hull of the two
signs of every cut with every constant translate. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Operator
open Finset Network
variable {n : ℕ} {p : Sites n} {b : Table n} {φ : Coordinates n}

theorem preserves_inequality (h : IsExtension p b φ) {ι : Type*} (s : Finset ι)
    (D : ι → Cut n) (a : ι → ℝ) (c : ℝ)
    (hyp : ∀ i, ∑ k ∈ s, a k * signed b (D k) i ≤ c) (x : Plane) :
    ∑ k ∈ s, a k * potential b φ (D k) x ≤ c := by
  have le : (∑ k ∈ s, a k • signed b (D k)) ≤ (fun _ => c) := by
    intro i
    simpa only [sum_apply,Pi.smul_apply,smul_eq_mul] using hyp i
  have bound := monotone_data h le x
  rw [constants h,map_sum,sum_apply] at bound
  simpa only [map_smul,Pi.smul_apply,smul_eq_mul,on_signed] using bound

def good (φ : Coordinates n) : Set (Weights n) :=
  {g | ∀ x y, |T φ g x - T φ g y| ≤ K * euclidean x y}

theorem good_convex (φ : Coordinates n) : Convex ℝ (good φ) := by
  intro f hf g hg a b ha hb one x y
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [add_sub_add_comm,← mul_sub,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hf x y) ha)
    (mul_le_mul_of_nonneg_left (hg x y) hb)).trans_eq (by rw [← add_mul,one,one_mul])

def translates (b : Table n) : Set (Weights n) :=
  {g | ∃ (D : Cut n) (c ε : ℝ), |ε| = 1 ∧ g = (fun _ => c) + ε • signed b D}

theorem convex_hull_bound (h : IsExtension p b φ) :
    convexHull ℝ (translates b) ⊆ good φ := by
  refine convexHull_min ?_ (good_convex φ)
  rintro _ ⟨D,c,e,he,rfl⟩ x y
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,constants h,on_signed]
  rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,he,one_mul]
  exact h.ordinary_cut D x y

end UltrametricPotentials.Operator
