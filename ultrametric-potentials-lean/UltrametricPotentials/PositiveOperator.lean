import Diameter
import Mathlib.Analysis.Convex.Combination

/-! Section 2.1. One choice of probability coordinates gives the same
linear operator for every site datum on a fixed real normed target. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Operator
open Finset Network Diameter
variable {n : ℕ} {p : Sites n} {b : Table n} {φ : Coordinates n}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def T (φ : Coordinates n) : (Fin n → E) →ₗ[ℝ] (Plane → E) where
  toFun := extend φ
  map_add' g h := by
    funext x
    simp [extend,smul_add,sum_add_distrib]
  map_smul' a g := by
    funext x
    simp only [extend,Pi.smul_apply,RingHom.id_apply,smul_sum]
    exact sum_congr rfl fun i _ => smul_comm _ _ _

theorem apply_T (φ : Coordinates n) (g : Fin n → E) (x : Plane) :
    T φ g x = ∑ i, φ x i • g i := rfl

theorem at_site (h : IsExtension p b φ) (g : Fin n → E) (i : Fin n) :
    T φ g (p i) = g i := site h g i

theorem on_segment (h : IsExtension p b φ) (g : Fin n → E) {i j : Fin n}
    (e : Eligible p b i j) {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    T φ g (interpolate (p i) (p j) t) = (1-t) • g i + t • g j :=
  Diameter.trace h g e lo hi

theorem constants (h : IsExtension p b φ) (c : E) (x : Plane) :
    T φ (fun _ => c) x = c := by
  rw [apply_T,← sum_smul,h.sum_one,one_smul]

theorem convex_constraints (h : IsExtension p b φ) {S : Set E} (cv : Convex ℝ S)
    {g : Fin n → E} (hg : ∀ i, g i ∈ S) (x : Plane) : T φ g x ∈ S :=
  cv.sum_mem (fun i _ => h.nonneg x i) (h.sum_one x) (fun i _ => hg i)

theorem positive (h : IsExtension p b φ) {g : Weights n} (hg : ∀ i, 0 ≤ g i)
    (x : Plane) : 0 ≤ T φ g x := by
  simp only [apply_T, smul_eq_mul]
  exact sum_nonneg fun i _ => mul_nonneg (h.nonneg x i) (hg i)

theorem monotone_data (h : IsExtension p b φ) : Monotone (T (E:=ℝ) φ) := by
  intro f g fg x
  simp only [apply_T, smul_eq_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (fg i) (h.nonneg x i)

theorem on_signed (φ : Coordinates n) (b : Table n) (D : Cut n) (x : Plane) :
    T φ (signed b D) x = potential b φ D x := by
  simp only [apply_T, smul_eq_mul, potential]
  exact sum_congr rfl fun i _ => mul_comm _ _

variable {ι : Type*}

theorem combination (h : IsExtension p b φ) (s : Finset ι) (D : ι → Cut n)
    (a : ι → ℝ) (c : ℝ) (x y : Plane) :
    let g : Weights n := (fun _ => c) + ∑ k ∈ s, a k • signed b (D k)
    |T φ g x - T φ g y| ≤ (K * ∑ k ∈ s, |a k|) * euclidean x y := by
  dsimp only
  rw [map_add,map_sum,Pi.add_apply,Pi.add_apply,constants h,constants h,add_sub_add_left_eq_sub]
  simp only [sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,on_signed,← sum_sub_distrib,← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,mul_comm K, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.ordinary_cut (D i) x y) (abs_nonneg _)

/-- Finite signed combinations of total absolute weight at most one,
up to adding an arbitrary constant. Repeated cuts are allowed. -/
def inAbsHullModConstants (b : Table n) (g : Weights n) : Prop :=
  ∃ (m : ℕ) (D : Fin m → Cut n) (a : Fin m → ℝ) (c : ℝ),
    (∑ i, |a i|) ≤ 1 ∧ g = (fun _ => c) + ∑ i, a i • signed b (D i)

theorem abs_hull_bound (h : IsExtension p b φ) {g : Weights n}
    (hg : inAbsHullModConstants b g) (x y : Plane) :
    |T φ g x - T φ g y| ≤ K * euclidean x y := by
  obtain ⟨m,D,a,c,le,rfl⟩ := hg
  exact (combination h univ D a c x y).trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left le Kpos.le).trans_eq (mul_one _)) (e_nonneg _ _))

end UltrametricPotentials.Operator
