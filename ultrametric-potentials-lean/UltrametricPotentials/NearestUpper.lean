import NonnegativeCoefficients
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Section 6.1. Nearest points above a compact set

For a fixed candidate b the closest vector above b has entries max(xᵢ,bᵢ).
This gives a nearest point in the sum with the positive orthant by a
minimum over the compact set alone. All squares use the Euclidean formula.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip.Averaging
open Intrinsic Finset Filter Topology
open scoped Classical Pointwise

variable {ι : Type} [Fintype ι] {s : Set (ι → ℝ)} {x y : ι → ℝ}

def upper (s : Set (ι → ℝ)) := s + Set.Ici 0

omit [Fintype ι] in
theorem mem_upper : y ∈ upper s ↔ ∃ b ∈ s, b ≤ y := by
  rw [upper, Set.mem_add]
  constructor
  · rintro ⟨b,hb,v,hv,rfl⟩
    exact ⟨b,hb,fun i => le_add_of_nonneg_right (hv i)⟩
  rintro ⟨b,hb,h⟩
  exact ⟨b,hb,y-b,fun i => sub_nonneg.mpr (h i),add_sub_cancel _ _⟩

omit [Fintype ι] in
theorem upper_closed (hs : IsCompact s) : IsClosed (upper s) :=
  isClosed_Ici.add_left_of_isCompact hs

def gapSq (x y : ι → ℝ) := ∑ i, (y i - x i)^2

def raised (x b : ι → ℝ) : ι → ℝ := fun i => max (x i) (b i)

theorem gap_continuous (x : ι → ℝ) : Continuous (fun b => gapSq x (raised x b)) := by
  unfold gapSq raised
  exact continuous_finset_sum _ (fun i _ =>
    ((continuous_const.max (continuous_apply i)).sub continuous_const).pow 2)

theorem raise_best (x : ι → ℝ) {b : ι → ℝ} (h : b ≤ y) :
    gapSq x (raised x b) ≤ gapSq x y := by
  apply sum_le_sum
  intro i _
  unfold raised
  rcases le_total (b i) (x i) with le|le
  · rw [max_eq_left le,sub_self]
    simpa using sq_nonneg (y i - x i)
  rw [max_eq_right le]
  exact pow_le_pow_left₀ (sub_nonneg.mpr le) (sub_le_sub_right (h i) _) 2

theorem nearest_upper (hs : IsCompact s) (ne : s.Nonempty) (x : ι → ℝ) :
    ∃ y ∈ upper s, x ≤ y ∧ IsMinOn (gapSq x) (upper s) y := by
  obtain ⟨b,hb,h⟩ := hs.exists_isMinOn ne (gap_continuous x).continuousOn
  refine ⟨raised x b,mem_upper.mpr ⟨b,hb,fun _ => le_max_right _ _⟩,
    fun _ => le_max_left _ _,isMinOn_iff.mpr ?_⟩
  intro z hz
  obtain ⟨c,hc,le⟩ := mem_upper.mp hz
  exact (isMinOn_iff.mp h c hc).trans (raise_best x le)

theorem gap_positive (h : x ≠ y) : 0 < gapSq x y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr hi.symm)⟩

theorem gap_dot (x y : ι → ℝ) :
    gapSq x y = dotProduct (y-x) y - dotProduct (y-x) x := by
  rw [← dotProduct_sub]
  simp only [dotProduct,gapSq,Pi.sub_apply,pow_two]

theorem segment_expansion (x y b : ι → ℝ) (t : ℝ) :
    gapSq x ((1-t) • y + t • b) =
      gapSq x y + t * (2 * (dotProduct (y-x) b - dotProduct (y-x) y) + t * gapSq y b) := by
  unfold gapSq dotProduct
  rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

/-- A negative linear term would decrease the squared distance along
the segment for small t > 0. -/
theorem nearest_halfspace (best : IsMinOn (gapSq x) s y) {b : ι → ℝ}
    (segment : ∀ t ∈ Set.Ioo (0:ℝ) 1, (1-t) • y + t • b ∈ s) :
    dotProduct (y-x) y ≤ dotProduct (y-x) b := by
  by_contra! bad
  have neg : 2 * (dotProduct (y-x) b - dotProduct (y-x) y) < 0 := by linarith only [bad]
  obtain ⟨t,ht,h⟩ := small_pos (tiny_affine neg (gapSq y b)) zero_lt_one
  have le := isMinOn_iff.mp best _ (segment t ht)
  rw [segment_expansion] at le
  exact (not_lt_of_ge le) (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht.1 h))

end UltrametricPotentials.Moments.Flip.Averaging
