import NetLevels
/-! Section 7.1. Charges, measured by exact step sums. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace UltrametricPotentials.Network
open Finset
open scoped Classical
variable {n m : ℕ} {b : Table n} {i j k : Fin n} {r : ℝ}

variable {C A B : Group n}

def tau (C A : Group n) : ℝ :=
  if Disjoint C A then 0 else if C ⊆ A then 1 else 1/2

theorem tau_miss (h : Disjoint C A) : tau C A = 0 := if_pos h

theorem tau_full (ne : C.Nonempty) (h : C ⊆ A) : tau C A = 1 := by
  obtain ⟨x,hx⟩ := ne
  have nd : ¬Disjoint C A := fun q => disjoint_left.mp q hx (h hx)
  simp [tau,nd,h]

theorem tau_unused (h : Disjoint C B) (A : Group n) :
    tau C (A ∪ B) = tau C A := by
  have sub : C ⊆ A ∪ B ↔ C ⊆ A := by
    refine ⟨fun e i hi => (mem_union.mp (e hi)).resolve_right (disjoint_left.mp h hi),
      fun e => e.trans subset_union_left⟩
  simp [tau,disjoint_union_right,h,sub]

theorem tau_branch (C A B : Group n) : tau C (A ∪ B) ≤ tau C A + tau C B := by
  by_cases a : Disjoint C A
  · rw [union_comm,tau_unused a,tau_miss a,zero_add]
  by_cases b : Disjoint C B
  · rw [tau_unused b,tau_miss b,add_zero]
  simp only [tau,if_neg a,if_neg b]
  split_ifs <;> norm_num

def price (C A : Group n) (i : Fin n) : ℝ := if i ∈ C then 0 else tau C A

def rate (b : Table n) (A : Group n) (i : Fin n) (r : ℝ) :=
  ∑ C ∈ classes b r univ, price C A i

def charge (b : Table n) (A : Group n) (i : Fin n) := -areaSum b (rate b A i)

theorem rate_eq (u : PositiveUltra b) (hr : r ∈ grid b) (A : Group n) (i : Fin n) :
    rate b A i r = (∑ C ∈ classes b r univ, tau C A) - tau (ball b r i) A := by
  have inside : ball b r i ∈ classes b r univ := mem_image_of_mem _ (mem_univ _)
  unfold rate
  calc
    _ = ∑ C ∈ classes b r univ, (tau C A - if C = ball b r i then tau C A else 0) := by
      apply sum_congr rfl
      intro C hc
      unfold price
      simp only [own_iff u hr hc]
      split <;> simp
    _ = _ := by rw [sum_sub_distrib,sum_ite_eq',if_pos inside]

theorem charge_empty (b : Table n) (i : Fin n) : charge b ∅ i = 0 := by
  simp [charge,areaSum,rate,price,tau]

theorem zero_inside (b : Table n) (i : Fin n) : charge b {i} i = 0 := by
  unfold charge areaSum
  rw [neg_eq_zero]
  apply sum_eq_zero
  intro t _
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro C _
  by_cases h : i ∈ C
  · exact if_pos h
  rw [price,if_neg h,tau_miss (by simpa using h : Disjoint C {i})]

theorem charge_all (u : PositiveUltra b) (i : Fin n) :
    charge b univ i = -heightSum b univ := by
  unfold charge heightSum areaSum
  congr 1
  apply sum_congr rfl
  intro r hr
  dsimp only
  rw [rate_eq u hr,tau_full ⟨i,own u hr i⟩ (subset_univ _)]
  have e : (∑ C ∈ classes b r univ, tau C univ) = ∑ _C ∈ classes b r univ, (1:ℝ) := by
    apply sum_congr rfl
    intro C hc
    obtain ⟨j,_,rfl⟩ := mem_image.mp hc
    exact tau_full ⟨j,own u hr j⟩ (subset_univ _)
  simp [e]

theorem charge_branch (b : Table n) (A B : Group n) (i : Fin n) :
    charge b A i + charge b B i ≤ charge b (A ∪ B) i := by
  unfold charge areaSum
  rw [← neg_add,neg_le_neg_iff,← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (width_pos ht).le
  unfold rate
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro C _
  by_cases h : i ∈ C <;> simp [price,h,tau_branch]

theorem first_mix (u : PositiveUltra b) (hr : r ∈ grid b) (D : Cut n) (i : Fin n) :
    tau (ball b r i) D.side - 1/2 =
      if i ∈ D.side then
        (if r ≤ nearest b i D.sideᶜ D.outside then 1 else 0) / 2
      else -((if r ≤ nearest b i D.side D.inside then 1 else 0) / 2) := by
  have self := own u hr i
  by_cases h : i ∈ D.side
  · rw [if_pos h]
    have od : ¬Disjoint (ball b r i) D.side := fun d => disjoint_left.mp d self h
    have eq : ball b r i ⊆ D.side ↔ r ≤ nearest b i D.sideᶜ D.outside := by
      constructor
      · intro e
        obtain ⟨j,hj,v⟩ := nearest_mem b i D.outside
        rw [← v]
        exact le_of_not_gt fun a => (mem_compl.mp hj) (e (in_ball.mpr a))
      · intro a j hj
        by_contra out
        exact not_le.mpr (in_ball.mp hj) (a.trans (nearest_le b i D.outside (mem_compl.mpr out)))
    simp only [tau,if_neg od,eq]
    split <;> norm_num
  · rw [if_neg h]
    have bad : ¬ball b r i ⊆ D.side := fun q => h (q self)
    have eq : Disjoint (ball b r i) D.side ↔ r ≤ nearest b i D.side D.inside := by
      constructor
      · intro e
        obtain ⟨j,hj,v⟩ := nearest_mem b i D.inside
        rw [← v]
        exact le_of_not_gt fun a => disjoint_left.mp e (in_ball.mpr a) hj
      · exact fun a => disjoint_left.mpr fun j hj m =>
          not_le.mpr (in_ball.mp hj) (a.trans (nearest_le b i D.inside m))
    simp only [tau,if_neg bad,eq]
    split <;> norm_num

theorem signed_sum (u : PositiveUltra b) (D : Cut n) (i : Fin n) :
    areaSum b (fun t => tau (ball b t i) D.side - 1/2) = signed b D i := by
  by_cases h : i ∈ D.side
  · obtain ⟨j,_,e⟩ := nearest_mem b i D.outside
    rw [signed_in b h,← e,← layer u i j]
    unfold areaSum
    rw [div_eq_mul_inv (∑ t ∈ grid b, width b t * (if t ≤ b i j then 1 else 0)),sum_mul]
    apply sum_congr rfl
    intro t ht
    dsimp only
    rw [first_mix u ht,if_pos h,← e]; ring
  · obtain ⟨j,_,e⟩ := nearest_mem b i D.inside
    rw [signed_out b h,← e,← layer u i j]
    unfold areaSum
    rw [div_eq_mul_inv (-∑ t ∈ grid b, width b t * (if t ≤ b i j then 1 else 0)),← sum_neg_distrib,sum_mul]
    apply sum_congr rfl
    intro t ht
    dsimp only
    rw [first_mix u ht,if_neg h,← e]
    ring

theorem offset (u : PositiveUltra b) (D : Cut n) :
    ∃ c : ℝ, ∀ i, charge b D.side i = signed b D i + c := by
  refine ⟨areaSum b (fun t => 1/2 - ∑ C ∈ classes b t univ, tau C D.side),fun i => ?_⟩
  rw [← signed_sum u]
  unfold charge areaSum
  rw [← sum_neg_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  rw [rate_eq u ht]
  ring

end UltrametricPotentials.Network
