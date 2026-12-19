import NetLaw
/-! Equation (7.3) for a parent array. The identity needs only incidence,
so the proof also holds without a separate acyclicity hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace UltrametricPotentials.Network
open Finset
open scoped Classical
variable {n m : ℕ} {b : Table n} {i j k : Fin n} {r : ℝ}

variable {Y X : Type*} [Fintype Y] [DecidableEq Y]
    {H : ℝ} {P : Group n → X → ℝ} {d : X → X → ℝ}

def kids (o : Y) (parent : Y → Y) (v : Y) :=
  (univ.erase o).filter fun w => parent w = v

def cost (o : Y) (parent : Y → Y) (d : X → X → ℝ) (x : Y → X) :=
  ∑ w ∈ univ.erase o, d (x (parent w)) (x w)

def balance (o : Y) (parent : Y → Y) (P : Group n → X → ℝ)
    (x : Y → X) (B : Y → Group n) (v : Y) :=
  P (B v) (x v) - ∑ w ∈ kids o parent v, P (B w) (x v)

theorem telescope (h : Law d H P) (o : Y) (parent : Y → Y) (x : Y → X)
    (B : Y → Group n) (top : B o = univ) :
    H + ∑ v, balance o parent P x B v ≤ K * cost o parent d x := by
  have lower : (∑ w ∈ univ.erase o, (P (B w) (x w) - P (B w) (x (parent w)))) ≤
      K * cost o parent d x := by
    rw [cost,mul_sum]
    exact sum_le_sum fun w _ => h.step _ _ _
  have eq : ∑ v, ∑ w ∈ kids o parent v, P (B w) (x v) =
      ∑ w ∈ univ.erase o, P (B w) (x (parent w)) := by
    rw [← sum_fiberwise (univ.erase o) parent (fun w => P (B w) (x (parent w)))]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro w hw
    rw [(mem_filter.mp hw).2]
  simp only [balance,sum_sub_distrib,eq]
  rw [← add_sum_erase _ (fun v => P (B v) (x v)) (mem_univ o),top,h.total]
  rw [sum_sub_distrib] at lower
  linarith only [lower]

theorem network_with_slack (h : Law d H P) (o : Y) (parent : Y → Y) (x : Y → X)
    (B : Y → Group n) (top : B o = univ)
    (below : ∀ v, (kids o parent v).Nonempty → B v = (kids o parent v).biUnion B) :
    let I := univ.filter fun v => (kids o parent v).Nonempty
    (∀ v ∈ I, 0 ≤ balance o parent P x B v) ∧
    H + (∑ v ∈ Iᶜ, P (B v) (x v)) + (∑ v ∈ I, balance o parent P x B v) ≤
      K * cost o parent d x := by
  intro I
  constructor
  · intro v hv
    have e := below v (mem_filter.mp hv).2
    unfold balance
    rw [e]
    exact sub_nonneg.mpr (h.branch _ _ _)
  · have eq : (∑ v ∈ Iᶜ, P (B v) (x v)) = ∑ v ∈ Iᶜ, balance o parent P x B v := by
      apply sum_congr rfl
      intro v hv
      have no : ¬(kids o parent v).Nonempty :=
        fun a => mem_compl.mp hv (mem_filter.mpr ⟨mem_univ _,a⟩)
      simp [balance,not_nonempty_iff_eq_empty.mp no]
    rw [eq,add_assoc,add_comm (∑ v ∈ Iᶜ, _),sum_add_sum_compl]
    exact telescope h o parent x B top

end UltrametricPotentials.Network
