import Lemma52

/-!
# The application immediately following Lemma 5.2

The algebraic estimate applies to every comparison placement with the
same squared side lengths. Existence of a feasible perturbation decreasing
the chosen diagonal is a separate geometric question.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments
open Finset
variable {p q : ℕ → Plane} {n : ℕ} {σ w : Table}

def weightedEnergy (n : ℕ) (w : Table) (p : ℕ → Plane) : ℝ :=
  ∑ ij ∈ pairs n, w ij.1 ij.2 * distSq (p ij.1) (p ij.2)

def FixedSides (n : ℕ) (p q : ℕ → Plane) : Prop :=
  ∀ i j, i < j → j ≤ n → (i+1 = j ∨ (i = 0 ∧ j = n)) →
    distSq (q i) (q j) = distSq (p i) (p j)

def AgreesOnDiagonals (n : ℕ) (σ w : Table) : Prop :=
  ∀ i j, i+1 < j → j ≤ n → (0 < i ∨ j < n) → σ i j = w i j

def dx (p q : ℕ → Plane) (i : ℕ) := (q i).1 - (p i).1
def dy (p q : ℕ → Plane) (i : ℕ) := (q i).2 - (p i).2

theorem change_weights (fix : FixedSides n p q) (agree : AgreesOnDiagonals n σ w) :
    weightedEnergy n w q - weightedEnergy n w p =
      weightedEnergy n σ q - weightedEnergy n σ p := by
  unfold weightedEnergy
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro ij hij
  obtain ⟨lt,le⟩ := mem_pairs.mp hij
  by_cases side : ij.1+1 = ij.2 ∨ (ij.1 = 0 ∧ ij.2 = n)
  · rw [fix _ _ lt le side,sub_self,sub_self]
  rw [agree _ _ (by omega) le (by omega)]

theorem Equilibrium.variation (e : Equilibrium p n σ) (q : ℕ → Plane) :
    weightedEnergy n σ q - weightedEnergy n σ p =
      stressForm n σ (dx p q) + stressForm n σ (dy p q) := by
  calc
    _ = stressForm n σ (dx p q) + stressForm n σ (dy p q) +
        2 * pairing n σ (fun i => (p i).1) (dx p q) +
        2 * pairing n σ (fun i => (p i).2) (dy p q) := by
      unfold weightedEnergy stressForm pairing
      rw [← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro ij _
      simp only [dx,dy,distSq]
      ring
    _ = _ := by
      rw [e.first.pairing_zero e.symm,e.second.pairing_zero e.symm]
      ring

theorem variation_identity (e : Equilibrium p n σ) (fix : FixedSides n p q)
    (agree : AgreesOnDiagonals n σ w) :
    weightedEnergy n w q - weightedEnergy n w p =
      stressForm n σ (dx p q) + stressForm n σ (dy p q) :=
  (change_weights fix agree).trans (e.variation q)

theorem energy_le (polygon : StrictPolygon p n) (e : Equilibrium p n σ)
    (diag : NonnegDiagonals n σ) (fix : FixedSides n p q) (agree : AgreesOnDiagonals n σ w) :
    weightedEnergy n w q ≤ weightedEnergy n w p := by
  apply sub_nonpos.mp
  rw [variation_identity e fix agree]
  exact add_nonpos (lemma_5_2 polygon e diag _) (lemma_5_2 polygon e diag _)

/-- Under the strictness condition, energy equality forces an affine
comparison in each displacement coordinate. -/
theorem energy_eq_iff (polygon : StrictPolygon p n) (e : Equilibrium p n σ)
    (diag : NonnegDiagonals n σ) (fix : FixedSides n p q) (agree : AgreesOnDiagonals n σ w)
    (across : n = 2 ∨ 0 < σ 1 n) :
    weightedEnergy n w q = weightedEnergy n w p ↔
      AffineOnVertices p n (dx p q) ∧ AffineOnVertices p n (dy p q) := by
  rw [← sub_eq_zero,variation_identity e fix agree,← stress_zero_iff_affine polygon e diag across,
    ← stress_zero_iff_affine polygon e diag across]
  have a : stressForm n σ (dx p q) ≤ 0 := lemma_5_2 polygon e diag _
  have b : stressForm n σ (dy p q) ≤ 0 := lemma_5_2 polygon e diag _
  constructor
  · intro eq; constructor <;> linarith only [a,b,eq]
  · rintro ⟨x,y⟩; rw [x,y,zero_add]

/-- The minimum and tie-break are stated only against this particular
competitor. They hold whenever both belong to the given feasible family
and p was selected by the lexicographic rule of the manuscript. -/
theorem no_shorter_diagonal (polygon : StrictPolygon p n) (e : Equilibrium p n σ)
    (diag : NonnegDiagonals n σ) (fix : FixedSides n p q) (agree : AgreesOnDiagonals n σ w)
    (minimum : weightedEnergy n w p ≤ weightedEnergy n w q)
    (tie : weightedEnergy n w q = weightedEnergy n w p → distSq (p 0) (p 2) ≤ distSq (q 0) (q 2))
    (shorter : distSq (q 0) (q 2) < distSq (p 0) (p 2)) : False :=
  not_le.mpr shorter (tie (le_antisymm (energy_le polygon e diag fix agree) minimum))

end UltrametricPotentials.Moments
