import PositiveCoefficients

/-!
# Section 6.1. The passage to nonnegative coefficients

Choose a minimizer for a over the compact set of good vectors. For
each ε > 0 use the positive-weight theorem with coefficients a + ε.
Nonnegativity of squared distances permits discarding ε on the left.
Only the right-hand side needs a limit, for a fixed competitor.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset Filter Topology
open scoped Classical

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {X : Model n}
  {w cap : Moments.Table} {z : Presentation n}

theorem continuous_pair_dot (a : PairVector n) :
    Continuous (fun b : PairVector n => dotProduct a b) := by
  unfold dotProduct
  exact continuous_finset_sum _ (fun i _ => continuous_const.mul (continuous_apply i))

theorem perturb_dot_le (a : PairVector n) {ε : ℝ} (he : 0 ≤ ε) (z : Presentation n) :
    dotProduct a (squares z) ≤ dotProduct (fun e => a e + ε) (squares z) := by
  apply sum_le_sum
  intro e _
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he) (sq_nonneg _)

theorem perturb_dot_limit (a b : PairVector n) :
    Tendsto (fun ε : ℝ => dotProduct (fun e => a e + ε) b)
      (𝓝[>] (0:ℝ)) (𝓝 (dotProduct a b)) := by
  have cont : Continuous (fun ε : ℝ => dotProduct (fun e => a e + ε) b) := by
    unfold dotProduct
    exact continuous_finset_sum _ (fun _ _ =>
      (continuous_const.add continuous_id).mul continuous_const)
  simpa only [add_zero] using (cont.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))

/-- Even when some coefficients vanish there exists a good global
minimizer. No assertion about all minimizers or tie-breaks is needed. -/
theorem good_minimum_nonneg
    (lower : ∀ x y, costs D lab x y ≤ cornerDist X.pattern.faces n X.p x.val y.val)
    (ih : SmallerCoordinates n D) (a : PairVector n) (ha : ∀ e, 0 ≤ a e) :
    ∃ z ∈ goodFamily D lab (inputCaps X) (inputSides X D lab),
      ∀ (T : Pattern n) (p : Config), Admissible T (occurrenceCosts D lab) (inputCaps X) p →
        dotProduct a (squares z) ≤ dotProduct a (squares (T,p)) := by
  obtain ⟨_,⟨z,hz,rfl⟩,best⟩ := (task_A4 X D lab).exists_isMinOn
    (goodSquares_nonempty lower ih) (continuous_pair_dot a).continuousOn
  refine ⟨z,hz,?_⟩
  intro T p ok
  apply ge_of_tendsto (perturb_dot_limit a (squares (T,p)))
  filter_upwards [self_mem_nhdsWithin] with ε he
  have pos : ∀ e, 0 < a e + ε := fun e => add_pos_of_nonneg_of_pos (ha e) he
  obtain ⟨u,win,good⟩ := task_B_good_minimizer lower ih (positive_coefficients pos)
  have first := isMinOn_iff.mp best (squares u) ⟨u,⟨win.1,good⟩,rfl⟩
  exact first.trans ((perturb_dot_le a (le_of_lt he) u).trans (winner_dot_le win ok))

theorem good_support_nonneg
    (lower : ∀ x y, costs D lab x y ≤ cornerDist X.pattern.faces n X.p x.val y.val)
    (ih : SmallerCoordinates n D) (a : PairVector n) (ha : ∀ e, 0 ≤ a e) :
    ∃ b ∈ goodSquares X D lab, IsMinOn (dotProduct a) (goodSquares X D lab) b ∧
      dotProduct a b ≤ dotProduct a (squares (X.pattern,X.p)) := by
  obtain ⟨z,hz,best⟩ := good_minimum_nonneg lower ih a ha
  refine ⟨squares z,⟨z,hz,rfl⟩,isMinOn_iff.mpr ?_,best _ _ (input_admissible lower)⟩
  rintro _ ⟨y,hy,rfl⟩
  exact best _ _ hy.1.2

end UltrametricPotentials.Moments.Flip
