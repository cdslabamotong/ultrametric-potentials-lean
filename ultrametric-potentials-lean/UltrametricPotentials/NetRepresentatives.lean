import NetMST
import NetContact
/-! Nearest marked representatives with deterministic ties. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace UltrametricPotentials.Network
open Finset
open scoped Classical
variable {n m : ℕ} {b : Table n} {i j k : Fin n} {r : ℝ}

variable {R C : Group n}

def fiber (f : Fin n → Fin n) (i : Fin n) := univ.filter (fun k => f k = i)

theorem representatives (u : PositiveUltra b) (ne : R.Nonempty) :
    ∃ f : Fin n → Fin n, (∀ i, f i ∈ R) ∧
      (∀ i j, j ∈ R → b i (f i) ≤ b i j) ∧
      ∀ i k, (∀ j ∈ R, b i k < b i j) → f i = f k := by
  let W (i : Fin n) := R.filter (fun j => b i j = nearest b i R ne)
  have non (i : Fin n) : (W i).Nonempty := by
    obtain ⟨j,hj,e⟩ := nearest_mem b i ne
    exact ⟨j,mem_filter.mpr ⟨hj,e⟩⟩
  let f := fun i => (W i).min' (non i)
  have hf (i : Fin n) := mem_filter.mp ((W i).min'_mem (non i))
  refine ⟨f,fun i => (hf i).1,fun i j hj => (hf i).2.le.trans (nearest_le b i ne hj),?_⟩
  intro i k lt
  have e : W i = W k := by
    ext j
    simp only [W,mem_filter,nearest_eq u ne lt]
    exact and_congr_right fun hj => by rw [u.far (lt j hj)]
  apply le_antisymm
  · exact min'_le _ _ (e.symm ▸ (show f k ∈ W k from min'_mem _ _))
  exact min'_le _ _ (e ▸ (show f i ∈ W i from min'_mem _ _))

theorem price_count (u : PositiveUltra b) (hr : r ∈ grid b)
    (hc : C ∈ classes b r univ) (f : Fin n → Fin n) (inside : ∀ i, f i ∈ R)
    (best : ∀ i j, j ∈ R → b i (f i) ≤ b i j)
    (ties : ∀ i k, (∀ j ∈ R, b i k < b i j) → f i = f k) :
    (∑ j ∈ R, price C (fiber f j) j) = if C ∈ classes b r R then 0 else 1 := by
  by_cases meet : C ∈ classes b r R
  · rw [if_pos meet]
    obtain ⟨a,ha,rfl⟩ := mem_image.mp meet
    apply sum_eq_zero
    intro j _
    by_cases m : j ∈ ball b r a
    · exact if_pos m
    rw [price,if_neg m]
    apply tau_miss
    apply disjoint_left.mpr
    intro k hk h
    have e := (mem_filter.mp h).2
    have le := best k a ha
    rw [e] at le
    exact m (in_ball.mpr ((u.tri a k j).trans_lt (max_lt (in_ball.mp hk)
      (le.trans_lt ((u.symm k a).trans_lt (in_ball.mp hk))))))
  rw [if_neg meet]
  obtain ⟨i,_,rfl⟩ := mem_image.mp hc
  have miss (j) (hj : j ∈ R) : ¬ b i j < r :=
    fun lt => meet (mem_image.mpr ⟨j,hj,(same_ball u lt).symm⟩)
  have const (k) (hk : k ∈ ball b r i) : f k = f i :=
    (ties i k fun j hj => (in_ball.mp hk).trans_le (le_of_not_gt (miss j hj))).symm
  rw [sum_eq_single_of_mem (f i) (inside i)]
  · rw [price,if_neg (fun h => miss _ (inside i) (in_ball.mp h))]
    exact tau_full ⟨i,own u hr i⟩ fun k hk => mem_filter.mpr ⟨mem_univ _,const k hk⟩
  intro j hj ne
  rw [price,if_neg (fun h => miss j hj (in_ball.mp h))]
  exact tau_miss (disjoint_left.mpr fun k hk a =>
    ne ((mem_filter.mp a).2.symm.trans (const k hk)))

theorem marked_charges (u : PositiveUltra b) (ne : R.Nonempty) :
    ∃ f : Fin n → Fin n, R.biUnion (fiber f) = univ ∧
      heightSum b univ + ∑ j ∈ R, charge b (fiber f j) j = mst b R := by
  obtain ⟨f,h,best,ties⟩ := representatives u ne
  refine ⟨f,eq_univ_of_forall (fun i => mem_biUnion.mpr
    ⟨f i,h i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩),?_⟩
  rw [ultra_mst u ne]
  unfold heightSum charge areaSum
  rw [sum_neg_distrib,sum_comm (s := R),← sub_eq_add_neg,← sum_sub_distrib]
  apply sum_congr rfl
  intro t ht
  dsimp only
  rw [← mul_sum,← mul_sub]
  congr 1
  unfold rate
  rw [sum_comm]
  have sub : classes b t R ⊆ classes b t univ := image_mono (ball b t) (subset_univ R)
  have e : (∑ C ∈ classes b t univ, ∑ j ∈ R, price C (fiber f j) j) =
      ∑ C ∈ classes b t univ, ((1:ℝ) - if C ∈ classes b t R then 1 else 0) := by
    apply sum_congr rfl
    intro C hc
    rw [price_count u ht hc f h best ties]
    split <;> norm_num
  rw [e,sum_sub_distrib,← sum_filter,
    show (classes b t univ).filter (· ∈ classes b t R) = classes b t R by
      ext C; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => sub h)]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  ring

theorem marked_metric {X : Type*} [DecidableEq X] {d : X → X → ℝ}
    (sym : ∀ x y, d x y = d y x) (nn : ∀ x y, 0 ≤ d x y)
    (u : PositiveUltra b) (ne : R.Nonempty) (p : Fin n → X) (φ : X → Weights n)
    (site : ∀ i, φ (p i) = vertex i) (law : Law d (heightSum b univ) (mix b id φ)) :
    Real.sqrt 3 / 2 * mst b R ≤ steiner d (R.image p) := by
  obtain ⟨f,hf,e⟩ := marked_charges u ne
  apply steiner_lower
  intro E sp
  have c := contact law sym nn R ne p (fiber f) hf E sp
  simp only [mix_vertex b id (site _),id_eq] at c
  rw [e] at c
  exact normalize c

end UltrametricPotentials.Network
