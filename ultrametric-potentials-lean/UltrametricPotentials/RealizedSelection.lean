import PresentationMetric

/-!
# From compact selection to the positive-disk theorems of Section 5
An indexed realization with the specified triangular faces is still
required. Neither a first-order optimality condition nor a comparison
with nearby placements or fans is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Present
open Finset Collapse Vary Perturb Topology Filter
open scoped Classical
variable {n l i j k r : ℕ} {K L : Faces} {p q : Config} {b cap w : Moments.Table}

open Intrinsic
variable {X : Type*} [MetricSpace X] {D E : X → Plane} {C : Finset X}
  {F : Finset (Set X)} {v : ℕ → X} {R : Triangulation (D ∘ v) n}
  {W U : Set X} {x y : X} {T : Pattern n} {g : X → Node} {z : Presentation n}

variable {d e : Moments.Table}

theorem Global.transfer (h : Global n b cap w d) (size : 2 ≤ n)
    (eq : SameTable n d e) : Global n b cap w e := by
  intro U q feasible
  unfold Preferred
  rw [← objective_congr eq w,← eq 0 (Nat.zero_le _) 2 size]
  exact h U q feasible

/-- In particular, an orientation-preserving change of presentation with
unchanged corner distances preserves feasibility and both comparisons. -/
theorem Winner.transfer (h : Winner b cap w z) (o : Oriented T.faces p)
    (eq : SameTable n (table z) (cornerDist T.faces n p)) :
    Winner b cap w (T,normalize n p) := by
  have f : Admissible T b cap p := ⟨o,eq.transfer h.bounds⟩
  refine ⟨⟨normal_normalize _ _,f.normalized⟩,?_⟩
  change Global n b cap w (cornerDist T.faces n (normalize n p))
  rw [corner_normalize]
  exact h.2.transfer T.size eq

/-- Use the actual metric of the initial indexed disk for the caps. -/
theorem exists_from_indexed (M : Indexed D C F v R) (a : Matches D v F T)
    (lower : ∀ i j, i < j → j ≤ n → b i j ≤ dist (v i) (v j)) (w : Moments.Table) :
    ∃ y : Presentation n, Winner b (corners v) w y ∧
      Preferred n w (table y) (corners v) := by
  have eq : SameTable n (corners v) (cornerDist T.faces n (D ∘ v)) :=
    a.original M (fun _ _ => rfl)
  have old : Within n b (corners v) (corners v) :=
    fun i j lt le => ⟨lower i j lt le,fun _ => le_rfl⟩
  have feas : Admissible T b (corners v) (D ∘ v) := ⟨a.strict.weak,eq.transfer old⟩
  obtain ⟨y,h⟩ := exists_from_competitor feas w
  refine ⟨y,h,?_⟩
  unfold Preferred
  rw [objective_congr eq w,eq 0 (Nat.zero_le _) 2 T.size]
  exact h.compare feas

theorem Global.local_minimum (h : Global n b cap w (corners v))
    (M : Indexed D C F v R) (a : Matches D v F T) :
    LocalMinimum D F v n b cap w := by
  apply Eventually.of_forall
  intro p _ pres E placed within
  have eq := a.metric M placed
  have o : Oriented T.faces p := by
    intro i j k ij jk m
    have hk : k ≤ n := mem_vertices.mp (T.face_bound m (by simp))
    exact (pres i (by omega) j (by omega) k hk (a.strict i j k ij jk m)).le
  rw [objective_congr eq w]
  exact (h T p ⟨o,eq.transfer within⟩).1

theorem Winner.comparisons (h : Winner b cap w z) (M : Indexed D C F v R)
    (a : Matches D v F z.1) (same : ∀ i ≤ n, D (v i) = z.2 i) :
    Within n b cap (corners v) ∧ LocalMinimum D F v n b cap w ∧
      Selected n b cap w (corners v) (D (v 0)) := by
  have eq : SameTable n (table z) (corners v) := reverse_table (a.original M same)
  have chosen := h.2.transfer z.1.size eq
  exact ⟨eq.transfer h.bounds,chosen.local_minimum M a,chosen.fan _⟩

/-- Every matching positive realization of a selected minimizer with four
or more corners has an active diagonal. -/
theorem Winner.active (h : Winner b cap w z) (M : Indexed D C F v R)
    (a : Matches D v F z.1) (same : ∀ i ≤ n, D (v i) = z.2 i)
    (size : 3 ≤ n) (pos : PositiveWeights n w) : Active n b (corners v) := by
  obtain ⟨bounds,localMin,fan⟩ := h.comparisons M a same
  exact selected_active M a.triangular size pos bounds localMin fan

theorem Winner.visible (h : Winner b cap w z) (M : Indexed D C F v R)
    (a : Matches D v F z.1) (same : ∀ i ≤ n, D (v i) = z.2 i)
    (size : 3 ≤ n) (pos : PositiveWeights n w) (ultra : UltraBounds n b) :
    ∃ i j, i+1 < j ∧ j ≤ n ∧ (0 < i ∨ j < n) ∧ dist (v i) (v j) = b i j ∧
      VisibleDiagonal D C v n i j := by
  obtain ⟨bounds,localMin,fan⟩ := h.comparisons M a same
  exact selected_visible M a.triangular size pos ultra bounds localMin fan

end UltrametricPotentials.Moments.Present
