import NetPlane
import Mathlib.Tactic.FinCases

/-!
# Lower bound for all real 1-Lipschitz data with prescribed traces

Only three sites are needed. We allow a different extension for each
datum. No linearity assumption on the extension procedure is used.
Index 0 is u, 1 is v, 2 is w in the manuscript.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace UltrametricPotentials.TraceObstruction
open Network

def sites (a : ℝ) : Sites 3 := fun i =>
  if i = 0 then (1,0) else if i = 1 then (0,0)
  else (a^2/2,Real.sqrt (a^2-a^4/4))

def length (a : ℝ) : Table 3 := fun i j =>
  if i = j then 0 else if i = 0 ∨ j = 0 then 1 else a

variable {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
include ha ha1

theorem ultra : PositiveUltra (length a) := by
  constructor
  · intro i; simp [length]
  · intro i j ne
    rw [length,if_neg ne]
    split <;> first | exact ha | norm_num
  · intro i j
    simp only [length,eq_comm,or_comm]
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [length,max_def] <;> (try split_ifs) <;> linarith

theorem root : Real.sqrt (a^2-a^4/4)^2 = a^2-a^4/4 := by
  apply Real.sq_sqrt
  have h := (sq_lt_sq₀ ha.le (by norm_num : (0:ℝ) ≤ 1)).mpr ha1
  nlinarith only [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr h.le),sq_nonneg a]

theorem realized : siteDist (sites a) = length a := by
  funext i j
  apply (sq_eq_sq₀ (e_nonneg _ _) ((ultra ha ha1).nonneg i j)).mp
  rw [(euclidean_spec _ _).2]
  have r := root ha ha1
  fin_cases i <;> fin_cases j <;> norm_num [sites,distSq,length] <;> nlinarith only [r]

theorem inj : Function.Injective (sites a) := by
  intro i j h
  by_contra bad
  have pos := (ultra ha ha1).pos bad
  rw [← realized ha ha1,siteDist,h] at pos
  have sq := (euclidean_spec (sites a j) (sites a j)).2
  simp [distSq] at sq
  exact pos.ne' sq

theorem bottleneck : IsBottleneck (sites a) (length a) := by
  obtain ⟨b,hb⟩ := exists_bottleneck (sites a)
  have e : length a = b := by
    funext i j
    apply le_antisymm
    · exact restriction (ultra ha ha1) id (fun k l => by rw [realized ha ha1]; exact le_rfl) hb i j
    · rw [← realized ha ha1]
      exact direct_le hb i j
  rwa [e]

def Bound (C : ℝ) : Prop :=
  ∀ (p : Sites 3), Function.Injective p → ∀ b, IsBottleneck p b →
    ∀ g : Fin 3 → ℝ, (∀ i j, |g i - g j| ≤ b i j) →
    ∃ F : Plane → ℝ, (∀ i, F (p i) = g i) ∧
      (∀ i j, Eligible p b i j → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        F (interpolate (p i) (p j) t) = (1-t)*g i + t*g j) ∧
      ∀ x y, |F x - F y| ≤ C * euclidean x y

theorem family {C : ℝ} (bound : Bound C) : 2 - a ≤ C^2 := by
  have hb := bottleneck ha ha1
  have u := ultra ha ha1
  let g := length a 2
  have lip (i j : Fin 3) : |g i - g j| ≤ length a i j := by
    have i1 := (u.tri 2 j i).trans (max_le_add_of_nonneg (u.nonneg _ _) (u.nonneg _ _))
    have j1 := (u.tri 2 i j).trans (max_le_add_of_nonneg (u.nonneg _ _) (u.nonneg _ _))
    rw [u.symm j i] at i1
    change |length a 2 i - length a 2 j| ≤ _
    rw [abs_le]
    constructor <;> linarith only [i1,j1]
  obtain ⟨F,atSite,tr,hF⟩ := bound _ (inj ha ha1) _ hb g lip
  have el : Eligible (sites a) (length a) 1 0 := by
    constructor
    · decide
    · norm_num [sites,length,distSq]
  let z := interpolate (sites a 1) (sites a 0) a
  have dz : euclidean z (sites a 2)^2 = a^2*(2-a) := by
    rw [(euclidean_spec _ _).2]
    norm_num [z,sites,distSq,interpolate,show (2:Fin 3) ≠ 1 by decide,show (2:Fin 3) ≠ 0 by decide]
    nlinarith only [root ha ha1]
  have e : F z - F (sites a 2) = a*(2-a) := by
    rw [atSite,show F z = _ from tr 1 0 el a ha.le ha1.le]
    norm_num [g,length,show (2:Fin 3) ≠ 1 by decide,show (2:Fin 3) ≠ 0 by decide]
    ring
  have h := (le_abs_self _).trans (hF z (sites a 2))
  rw [e] at h
  have pos : 0 < 2 - a := by linarith
  have v := (sq_le_sq₀ (mul_pos ha pos).le ((mul_pos ha pos).le.trans h)).mpr h
  rw [mul_pow,mul_pow,dz] at v
  apply le_of_mul_le_mul_left _ (mul_pos (pow_pos ha 2) pos)
  linarith only [v]

omit ha ha1 in
theorem lower_bound {C : ℝ} (nn : 0 ≤ C) (bound : Bound C) : Real.sqrt 2 ≤ C := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) nn).mp
  rw [Real.sq_sqrt (by norm_num)]
  by_contra! low
  let a := min (1/2 : ℝ) ((2 - C^2)/2)
  have ap : 0 < a := lt_min (by norm_num) (half_pos (sub_pos.mpr low))
  have a1 : a < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have sm : a ≤ (2-C^2)/2 := min_le_right _ _
  linarith only [family ap a1 bound,sm,low]

/-- Finite transport in the form of an actual coupling for each pair.
The vertex and edge values are prescribed. The bound below holds even
without stating an additional continuity assumption on the coordinates. -/
def Coupled (C : ℝ) : Prop :=
  ∀ (p : Sites 3), Function.Injective p → ∀ b, IsBottleneck p b →
    ∃ φ : Coordinates 3, (∀ i k, φ (p i) k = vertex i k) ∧
      (∀ i j, Eligible p b i j → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ k,
        φ (interpolate (p i) (p j) t) k = (1-t)*vertex i k + t*vertex j k) ∧
      ∀ x y, ∃ π : Fin 3 → Fin 3 → ℝ, (∀ i j, 0 ≤ π i j) ∧
        (∀ i, ∑ j, π i j = φ x i) ∧ (∀ j, ∑ i, π i j = φ y j) ∧
        (∑ i, ∑ j, b i j * π i j) ≤ C * euclidean x y

omit ha ha1 in
theorem transport_lower {C : ℝ} (nn : 0 ≤ C) (h : Coupled C) : Real.sqrt 2 ≤ C := by
  apply lower_bound nn
  intro p hp b hb g hg
  obtain ⟨φ,v,tr,cp⟩ := h p hp b hb
  let F : Plane → ℝ := fun x => ∑ i, g i * φ x i
  have step (x y : Plane) : F x - F y ≤ C * euclidean x y := by
    obtain ⟨π,pos,row,col,cost⟩ := cp x y
    have e1 : F x = ∑ i, ∑ j, g i * π i j := by simp only [F,← Finset.mul_sum,row]
    have e2 : F y = ∑ i, ∑ j, g j * π i j := by
      rw [Finset.sum_comm]
      simp only [F,← Finset.mul_sum,col]
    rw [e1,e2,← Finset.sum_sub_distrib]
    apply le_trans _ cost
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hg i j)) (pos i j)
  refine ⟨F,?_,?_,?_⟩
  · intro i
    simp [F,v,vertex]
  · intro i j e t t0 t1
    simp [F,tr i j e t t0 t1,mul_add,Finset.sum_add_distrib,vertex]
    ring
  · intro x y
    rw [abs_le]
    constructor
    · have h' := step y x
      rw [e_symm y x] at h'
      linarith
    · exact step x y

#print axioms lower_bound
#print axioms transport_lower
end UltrametricPotentials.TraceObstruction
