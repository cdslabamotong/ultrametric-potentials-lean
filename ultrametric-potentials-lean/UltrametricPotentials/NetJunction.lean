import NetLaw
/-! Junction defect at one trivalent vertex. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace UltrametricPotentials.Network
open Finset
open scoped Classical
variable {n m : ℕ} {b : Table n} {i j k : Fin n} {r : ℝ}

variable {A B C : Group n}

def triple (C A B : Group n) : Prop :=
  ¬Disjoint C A ∧ ¬Disjoint C B ∧ ¬Disjoint C (A ∪ B)ᶜ

theorem tau_defect (h : Disjoint A B) (C : Group n) :
    tau C A + tau C B - tau C (A ∪ B) = if triple C A B then 1/2 else 0 := by
  by_cases a : Disjoint C A
  · have q := tau_unused a B
    rw [union_comm B A] at q
    simp [q,tau_miss a,triple,a]
  by_cases b : Disjoint C B
  · simp [tau_unused b,tau_miss b,triple,b]
  have x : ¬C ⊆ A := fun e => b (h.mono_left e)
  have y : ¬C ⊆ B := fun e => a (h.symm.mono_left e)
  have z : ¬Disjoint C (A ∪ B) := fun d => a (d.mono_right subset_union_left)
  have eq : Disjoint C (A ∪ B)ᶜ ↔ C ⊆ A ∪ B := by
    simp only [disjoint_left,mem_compl,not_not]
    rfl
  simp only [tau,if_neg a,if_neg b,if_neg x,if_neg y,if_neg z,triple,eq,
    a,b,not_false_eq_true,true_and]
  split_ifs <;> first | contradiction | norm_num

theorem charge_defect (b : Table n) (h : Disjoint A B) (i : Fin n) :
    charge b (A ∪ B) i - (charge b A i + charge b B i) =
    ∑ t ∈ grid b, ∑ C ∈ classes b t univ,
      width b t * (if triple C A B then 1/2 else 0) * (if i ∈ C then 0 else 1) := by
  unfold charge areaSum
  rw [← neg_add,neg_sub_neg,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  unfold rate
  rw [← mul_add,← mul_sub,← sum_add_distrib,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro C _
  by_cases a : i ∈ C <;> simp [price,a,tau_defect h]

def gamma (b : Table n) (z : Weights n) (A B : Group n) :=
  ∑ t ∈ grid b, ∑ C ∈ classes b t univ,
    width b t * (if triple C A B then 1/2 else 0) * (1 - ∑ i ∈ C, z i)

variable {X : Type*} {φ : X → Weights n}

theorem junction (b : Table n) (h : Disjoint A B) (x : X) (total : ∑ i, φ x i = 1) :
    mix b id φ (A ∪ B) x - (mix b id φ A x + mix b id φ B x) =
    gamma b (φ x) A B := by
  unfold mix gamma
  rw [← sum_add_distrib,← sum_sub_distrib]
  simp only [id_eq,← add_mul,← sub_mul,charge_defect b h,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  apply sum_congr rfl
  intro C _
  have aux : (∑ i, (if i ∈ C then (0:ℝ) else 1) * φ x i) = 1 - ∑ i ∈ C, φ x i := by
    conv => rhs; rw [← total]
    have e : (∑ i ∈ C, φ x i) = ∑ i, if i ∈ C then φ x i else 0 := by
      rw [← sum_filter]
      simp
    rw [e,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    split <;> simp
  simp only [mul_assoc,← mul_sum,aux]

theorem junction_flat (u : PositiveUltra b) (z : Weights n)
    (h : Disjoint A B) (eq : ∀ i j k l, i ≠ j → k ≠ l → b i j = b k l) :
    gamma b z A B = 0 := by
  apply sum_eq_zero
  intro t ht
  apply sum_eq_zero
  intro C hc
  obtain ⟨i,_,rfl⟩ := mem_image.mp hc
  obtain ⟨⟨k,l⟩,_,rfl⟩ := mem_image.mp (mem_filter.mp ht).1
  have kl : k ≠ l := by
    intro e
    have q := grid_pos ht
    rw [e,u.diag] at q
    exact (lt_irrefl _ q)
  have same : ball b (b k l) i = {i} := by
    ext j
    rw [in_ball,mem_singleton]
    by_cases e : j = i
    · subst j
      simp [u.diag,u.pos kl]
    simp [e,eq i j k l (Ne.symm e) kl]
  have no : ¬triple {i} A B := by
    simp only [triple,disjoint_singleton_left,not_not]
    exact fun a => disjoint_left.mp h a.1 a.2.1
  simp [same,no]

end UltrametricPotentials.Network
