import Checks
import Mathlib.Data.Real.Archimedean

/-!
# Comparison with the original units in Draft 2
This file constructs the ordinary bottleneck lengths, proves that the squared
cut bound has exactly the stated constant, and isolates the remaining goal.
-/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials

/-- A small proof from completeness, using the density of positive squares.
This keeps the imports independent of the topology library. -/
theorem nonnegative_root (x : ℝ) (hx : 0 ≤ x) :
    ∃ y : ℝ, 0 ≤ y ∧ y ^ 2 = x := by
  let S := {y : ℝ | 0 ≤ y ∧ y ^ 2 ≤ x}
  have zero : (0 : ℝ) ∈ S := ⟨le_rfl, by simpa using hx⟩
  have ne : S.Nonempty := ⟨0, zero⟩
  have bounded : BddAbove S := by
    refine ⟨max 1 x, ?_⟩
    intro u hu
    rcases le_total u 1 with small | large
    · exact small.trans (le_max_left _ _)
    · exact ((le_self_pow₀ large (by decide : (2 : ℕ) ≠ 0)).trans hu.2).trans (le_max_right _ _)
  have hn : 0 ≤ sSup S := le_csSup bounded zero
  refine ⟨sSup S, hn, le_antisymm ?_ ?_⟩
  · by_contra! high
    obtain ⟨q, hq, h1, h2⟩ := exists_pow_btwn (by decide : (2 : ℕ) ≠ 0) high (hx.trans_lt high)
    have ub : sSup S ≤ q := by
      apply csSup_le ne
      intro u hu
      exact (sq_le_sq₀ hu.1 hq.le).mp (hu.2.trans h1.le)
    exact (not_lt_of_ge ((sq_le_sq₀ hn hq.le).mpr ub)) h2
  · by_contra! low
    obtain ⟨q, hq, h1, h2⟩ :=
      exists_pow_btwn (by decide : (2 : ℕ) ≠ 0) low ((sq_nonneg _).trans_lt low)
    have member : q ∈ S := ⟨hq.le, h2.le⟩
    exact (not_lt_of_ge ((sq_le_sq₀ hq.le hn).mpr (le_csSup bounded member))) h1

variable {n : ℕ} {p : Sites n} {b : Table n}

/-- The table used in the statement exists for every placement. -/
theorem exists_bottleneck (p : Sites n) : ∃ b : Table n, IsBottleneck p b :=
  exists_bottleneck_of_roots p nonnegative_root

theorem exists_unique_bottleneck (p : Sites n) : ∃! b : Table n, IsBottleneck p b := by
  obtain ⟨b, hb⟩ := exists_bottleneck p
  exact ⟨b, hb, fun _ hc => hc.unique hb⟩

/-- The prescribed Euclidean distance in ordinary length units. -/
def euclidean (x y : Plane) : ℝ :=
  Classical.choose (nonnegative_root (distSq x y) (distSq_nonneg x y))

theorem euclidean_spec (x y : Plane) :
    0 ≤ euclidean x y ∧ euclidean x y ^ 2 = distSq x y :=
  Classical.choose_spec (nonnegative_root (distSq x y) (distSq_nonneg x y))

theorem eligible_iff_length (hb : IsBottleneck p b) {i j : Fin n} :
    Eligible p b i j ↔ i ≠ j ∧ euclidean (p i) (p j) = b i j := by
  obtain ⟨hd, hd2⟩ := euclidean_spec (p i) (p j)
  unfold Eligible
  rw [← hd2, sq_eq_sq₀ hd (hb.nonneg i j)]

/-- r is the nonnegative square root of 3. The equivalence holds pointwise
for any scalar difference a, in particular for each difference of potentials. -/
theorem cut_bound_iff (a : ℝ) (x y : Plane) {r : ℝ} (hr : 0 ≤ r) (hr2 : r ^ 2 = 3) :
    3 * a ^ 2 ≤ 4 * distSq x y ↔ |a| ≤ (2 / r) * euclidean x y := by
  have pos : 0 < r := by
    refine lt_of_le_of_ne hr ?_
    intro e
    rw [← e] at hr2
    norm_num at hr2
  obtain ⟨hd, hd2⟩ := euclidean_spec x y
  rw [div_mul_eq_mul_div, le_div_iff₀ pos, mul_comm |a| r,
      ← sq_le_sq₀ (mul_nonneg hr (abs_nonneg a)) (mul_nonneg (by norm_num) hd),
      mul_pow, mul_pow, sq_abs, hr2, hd2]
  norm_num

/-- This is the remaining geometric assertion, with the distance table fixed. -/
theorem theorem11_iff :
    Theorem11 ↔
    ∀ (n : ℕ), 2 ≤ n → ∀ p : Sites n, Function.Injective p →
      ∀ b, IsBottleneck p b → ∃ φ, IsExtension p b φ := by
  rw [separate_goals]
  exact ⟨fun h m hm P hi => (h m hm P hi).2,
    fun h m hm P hi => ⟨exists_bottleneck P, h m hm P hi⟩⟩

end UltrametricPotentials
