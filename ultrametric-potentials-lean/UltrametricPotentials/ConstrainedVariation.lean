import RootedTests
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Vary
open Intrinsic Perturb Filter Topology Finset
open scoped Classical
variable {X : Type*} [MetricSpace X] {n i j : ℕ}
  {D E U : X → Plane} {C : Finset X} {F : Finset (Set X)} {v : ℕ → X}
  {T : Triangulation (D ∘ v) n} {a b c : X} {s r : ℝ}

variable {u : Config} {m d cap w : Moments.Table} {B : Coordinates D v n}

theorem minimum_test (M : Indexed D C F v T) (size : 2 ≤ n) (pos : PositiveWeights n w)
    (old : Within n d cap (corners v)) (slack : Slack n d (corners v))
    (minim : Minimum B F d cap w) (vel : Matches (D ∘ v) u n m)
    (allowed : Allowed (D ∘ v) n d m) :
    ∃ g, Rate g (objective n w (corners v)) (work (D ∘ v) n (tau C v n w) u) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), (0 < t ∨ m = fun _ _ => 0) → objective n w (corners v) ≤ g t := by
  obtain ⟨q,h,track⟩ := (regular_disk M size).realize vel
  have path := h.anchor
  obtain ⟨g,rate,upper⟩ := energy_major M B pos path
  rw [work_relative] at rate
  refine ⟨g,rate,?_⟩
  have near := path.cont.tendsto
  rw [path.start] at near
  filter_upwards [near.eventually minim,path.orientation n,
    feasible M B old slack path (tracks_anchor track) allowed] with t ht sign ok dir
  exact (ht (anchor_fixed _ _ t) sign (ok dir)).trans (upper t)

theorem tests_of_minimum (M : Indexed D C F v T) (size : 2 ≤ n) (pos : PositiveWeights n w)
    (old : Within n d cap (corners v)) (slack : Slack n d (corners v))
    (minim : Minimum B F d cap w) : Tests (D ∘ v) n d (tau C v n w) := by
  constructor
  · intro u h
    obtain ⟨_,r,k⟩ := minimum_test M size pos old slack minim h (fun _ _ _ _ _ => .inl rfl)
    exact r.minimum (k.mono fun _ f => f (.inr rfl))
  intro e _ gap u h
  have allowed : Allowed (D ∘ v) n d (lowerOne e) := by
    intro i j _ _ _
    by_cases eq : (i,j) = e
    · subst e
      exact .inr ⟨by simp [lowerOne],gap⟩
    exact .inl (if_neg eq)
  obtain ⟨_,r,k⟩ := minimum_test M size pos old slack minim h allowed
  exact r.min_right (k.mono fun _ f hp => f (.inl hp))

def Sign (v : ℕ → X) (n : ℕ) (d η : Moments.Table) : Prop :=
  ∀ i j, i < j → j ≤ n → IsSide n i j → d i j < corners v i j → η i j ≤ 0

theorem first_variation (M : Indexed D C F v T) (size : 2 ≤ n) (pos : PositiveWeights n w)
    (old : Within n d cap (corners v)) (slack : Slack n d (corners v))
    (minim : Minimum B F d cap w) :
    ∃ η, Stationary (D ∘ v) n (routedStress C v n w η) ∧ Sign v n d η := by
  obtain ⟨η,zero,sign⟩ := multipliers (regular_disk M size)
    (tests_of_minimum M size pos old slack minim)
  refine ⟨η,?_,?_⟩
  · intro u
    have symm := fun i (_ : i ≤ n) j (_ : j ≤ n) =>
      routed_symm (C:=C) (v:=v) (n:=n) (w:=w) η i j
    rw [← work_eq_variation symm,← zero u]
    apply sum_congr rfl
    intro e he
    have lt := (mem_pairs.mp he).1
    simp only [routedStress,min_eq_left lt.le,max_eq_right lt.le,correction]
  intro i j lt le adj gap
  rw [← old_side M lt le adj] at gap
  exact sign (i,j) (mem_filter.mpr ⟨mem_pairs.mpr ⟨lt,le⟩,adj⟩) gap

theorem slack_side (M : Indexed D C F v T) (pos : PositiveWeights n w)
    {η : Moments.Table} (sign : Sign v n d η) (lt : i < j) (le : j ≤ n)
    (adj : IsSide n i j) (gap : d i j < corners v i j) :
    0 < routedStress C v n w η i j := by
  have strict := (pos _ _ lt le).trans_le
    (tau_lower M pos lt le (M.edge_clear (side_edge T lt le adj) lt))
  unfold IsSide at adj
  simp only [routedStress,min_eq_left lt.le,max_eq_right lt.le,if_pos adj]
  exact sub_pos.mpr ((sign i j lt le adj gap).trans_lt strict)

theorem equilibrium (M : Indexed D C F v T) (size : 2 ≤ n) (pos : PositiveWeights n w)
    (old : Within n d cap (corners v)) (slack : Slack n d (corners v))
    (minim : Minimum B F d cap w) :
    ∃ η, Equilibrium (D ∘ v) n (routedStress C v n w η) ∧
      VisibleStress D C v n (routedStress C v n w η) ∧ Sign v n d η ∧
      ∀ i j, i < j → j ≤ n → IsSide n i j → d i j < corners v i j →
        0 < routedStress C v n w η i j := by
  obtain ⟨η,h,sign⟩ := first_variation M size pos old slack minim
  exact ⟨η,h.equilibrium (fun i _ j _ => routed_symm η i j),
    M.visible_stress_iff.mpr (routed_law M pos η),sign,
    fun _ _ lt le => slack_side M pos sign lt le⟩

/-- Section 5.4 now uses only the two minimum comparisons. -/
theorem active_of_minimum (M : Indexed D C F v T) (size : 3 ≤ n) (pos : PositiveWeights n w)
    (old : Within n d cap (corners v)) (minim : Minimum B F d cap w)
    (selected : Selected n d cap w (corners v) (D (v 0))) : Active n d (corners v) := by
  apply active_diagonal M size pos old selected
  intro slack
  obtain ⟨η,h,_⟩ := first_variation M (by omega) pos old slack minim
  exact ⟨η,h⟩

end UltrametricPotentials.Moments.Vary
