import FanCompetitor
import RoutedVariation

/-!
# The comparison at a selected minimum

Use the primary objective with the intrinsic distance in every pair,
then the squared length of 02 as the secondary objective. The proof
needs the minimum inequalities only against positive fans with the
same root, lower bounds, and boundary caps.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Perturb
open Intrinsic Finset
variable {p q : ℕ → Plane} {n : ℕ} {b cap d w σ η : Moments.Table}

def objective (n : ℕ) (w d : Moments.Table) :=
  ∑ ij ∈ pairs n, w ij.1 ij.2 * d ij.1 ij.2 ^ 2

def Selected (n : ℕ) (b cap w d : Moments.Table) (root : Plane) : Prop :=
  ∀ q : ℕ → Plane, q 0 = root → FeasibleFan n b cap q →
    objective n w d ≤ objective n w (fanDist q n) ∧
    (objective n w (fanDist q n) = objective n w d →
      d 0 2 ^ 2 ≤ fanDist q n 0 2 ^ 2)

def Active (n : ℕ) (b d : Moments.Table) : Prop :=
  ∃ i j, i < j ∧ j ≤ n ∧ ¬ IsSide n i j ∧ d i j = b i j

theorem Within.slack_of_inactive (old : Within n b cap d) (no : ¬ Active n b d) :
    Slack n b d := by
  intro i j ij jn diag
  exact (old i j ij jn).1.lt_of_ne (fun eq => no ⟨i,j,ij,jn,diag,eq.symm⟩)

theorem SameTable.energy (orig : SameTable n d (lengths p)) (w : Moments.Table) :
    objective n w d = weightedEnergy n w p := by
  apply sum_congr rfl
  intro ij h
  obtain ⟨lt,le⟩ := mem_pairs.mp h
  rw [orig _ (lt.le.trans le) _ le,lengths,length_sq]

theorem PositivePolygon.energy (poly : PositivePolygon q n) (w : Moments.Table) :
    objective n w (fanDist q n) = weightedEnergy n w q :=
  SameTable.energy (fun _ hi _ hj => poly.fan_distance hi hj) w

/-- The strictly convex comparison argument with an arbitrary equilibrium
stress that agrees with the weights on diagonals. -/
theorem no_slack_minimum (size : 3 ≤ n) (poly : PositivePolygon p n)
    (orig : SameTable n d (lengths p)) (old : Within n b cap d) (slack : Slack n b d)
    (minim : Selected n b cap w d (p 0)) (e : Equilibrium p n σ)
    (diag : NonnegDiagonals n σ) (agree : AgreesOnDiagonals n σ w) : False := by
  obtain ⟨δ,pos,h⟩ := section_5_4 size poly orig old slack
  obtain ⟨q,change,shorter⟩ := h (δ/2) (half_pos pos) (half_lt_self pos)
  obtain ⟨minimum,tie⟩ := minim q (change.fixed 0 (by decide) (by decide)) change.feasible
  have upper : objective n w (fanDist q n) ≤ objective n w d := by
    rw [change.convex.energy w,orig.energy w]
    exact energy_le poly.strict e diag (change.fixed_sides orig) agree
  exact not_le.mpr shorter (tie (le_antisymm upper minimum))

variable {X : Type*} [MetricSpace X] {C : Finset X} {v : ℕ → X} {F : Finset (Set X)}
  {D : X → Plane} {T : Triangulation (D ∘ v) n}

def corners (v : ℕ → X) (i j : ℕ) := dist (v i) (v j)

theorem positive_of_disk (M : Indexed D C F v T) (size : 2 ≤ n)
    (e : Equilibrium (D ∘ v) n σ) (law : DiagonalLaw C v n σ) :
    PositivePolygon (D ∘ v) n := by
  obtain ⟨_,sign,sides⟩ := M.strict_polygon size e law
  have face := ((M.ordered_stars size e law).interval T.root
    (show 0 < 1 by decide) size le_rfl).base
  have pos : 0 < sign := pos_of_mul_pos_left
    (sides 0 (by omega) 1 (by omega) (Or.inl rfl) n le_rfl (by omega) (by omega)) face.le
  refine ⟨size,?_⟩
  intro a ha i hi adj c hc ca ci
  exact pos_of_mul_pos_right (sides a ha i hi adj c hc ca ci) pos.le

theorem metric_of_disk (M : Indexed D C F v T) (size : 2 ≤ n)
    (e : Equilibrium (D ∘ v) n σ) (law : DiagonalLaw C v n σ) :
    SameTable n (corners v) (lengths (D ∘ v)) := by
  intro i hi j hj
  by_cases eq : i = j
  · subst j; simp [corners,lengths,length,distSq]
  have h := M.corners_straight size e law hi hj eq
  unfold Straight at h
  simp only [corners,lengths,length,Function.comp_apply,h,Real.sqrt_sq dist_nonneg]

/-- The unperturbed fan has the same distances on the complete list
of corners as the original positive disk. -/
theorem retriangulation (M : Indexed D C F v T) (size : 2 ≤ n)
    (e : Equilibrium (D ∘ v) n σ) (law : DiagonalLaw C v n σ) :
    SameTable n (corners v) (fanDist (D ∘ v) n) := by
  intro i hi j hj
  rw [metric_of_disk M size e law i hi j hj,(positive_of_disk M size e law).fan_distance hi hj]

theorem disk_perturbation (M : Indexed D C F v T) (size : 3 ≤ n)
    (e : Equilibrium (D ∘ v) n σ) (stress : VisibleStress D C v n σ)
    (old : Within n b cap (corners v)) (slack : Slack n b (corners v)) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ →
      ∃ q, FanChange (D ∘ v) n b cap (corners v) t q ∧
        fanDist q n 0 2 ^ 2 < dist (v 0) (v 2) ^ 2 := by
  have law := M.visible_stress_iff.mp stress
  exact section_5_4 size (positive_of_disk M (by omega) e law)
    (metric_of_disk M (by omega) e law) old slack

/-- No nondegenerate selected minimum with all diagonal bounds slack
can satisfy the first variation equation for its routed coefficients. -/
theorem no_slack_disk (M : Indexed D C F v T) (size : 3 ≤ n)
    (pos : PositiveWeights n w) (old : Within n b cap (corners v))
    (minim : Selected n b cap w (corners v) (D (v 0)))
    (slack : Slack n b (corners v))
    (h : Stationary (D ∘ v) n (routedStress C v n w η)) : False := by
  have e := h.equilibrium (fun i _ j _ => routed_symm η i j)
  have law := routed_law M pos η
  have hn : 2 ≤ n := by omega
  exact no_slack_minimum size (positive_of_disk M hn e law) (metric_of_disk M hn e law)
    old slack minim e law.nonneg (M.routed_agrees hn e pos)

/-- The remaining variational input is only required in the branch
where all internal lower bounds are strict. -/
theorem active_diagonal (M : Indexed D C F v T) (size : 3 ≤ n)
    (pos : PositiveWeights n w) (old : Within n b cap (corners v))
    (minim : Selected n b cap w (corners v) (D (v 0)))
    (firstVariation : Slack n b (corners v) →
      ∃ η, Stationary (D ∘ v) n (routedStress C v n w η)) :
    Active n b (corners v) := by
  by_contra inactive
  have slack := old.slack_of_inactive inactive
  obtain ⟨_,h⟩ := firstVariation slack
  exact no_slack_disk M size pos old minim slack h

end UltrametricPotentials.Moments.Perturb
