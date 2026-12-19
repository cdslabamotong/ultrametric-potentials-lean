import MeshPlacement
import TightBoundary
import Lemma51

/-!
# Sections 5.2 and 5.3 for a positive triangulated disk
Only the primary, rooted local minimum is used to obtain stationarity.
The secondary minimum is used when passing to the active diagonal.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Vary
open Intrinsic Perturb Filter Topology Finset
open scoped Classical
variable {X : Type*} [MetricSpace X] {n i j : ℕ}
  {D E U : X → Plane} {C : Finset X} {F : Finset (Set X)} {v : ℕ → X}
  {T : Triangulation (D ∘ v) n} {a b c : X} {s r : ℝ}

variable {d cap w : Moments.Table}

def distances (F : Finset (Set X)) (v : ℕ → X) (E : X → Plane) (i j : ℕ) :=
  travel F E (v i) (v j)

/-- Comparison among nearby feasible, facewise affine placements of the
given triangulation. The root is fixed. No rates occur in this condition. -/
def LocalMinimum (D : X → Plane) (F : Finset (Set X)) (v : ℕ → X) (n : ℕ)
    (d cap w : Moments.Table) :=
  ∀ᶠ p in 𝓝 (D ∘ v), p 0 = D (v 0) → Preserves n (D ∘ v) p →
    ∀ E, Placement D v n F p E → Within n d cap (distances F v E) →
      objective n w (corners v) ≤ objective n w (distances F v E)

theorem local_comparison (M : Indexed D C F v T) (faces : Triangular D v n F)
    (minim : LocalMinimum D F v n d cap w) :
    ∃ B : Coordinates D v n, Minimum B F d cap w := by
  obtain ⟨B,h⟩ := coordinates_exist M faces
  exact ⟨B,minim.mono fun p hp fixed good => hp fixed good _ (h p)⟩

theorem stationary_at_minimum (M : Indexed D C F v T) (faces : Triangular D v n F)
    (size : 2 ≤ n) (pos : PositiveWeights n w)
    (old : Within n d cap (corners v)) (slack : Slack n d (corners v))
    (minim : LocalMinimum D F v n d cap w) :
    ∃ η, Stationary (D ∘ v) n (routedStress C v n w η) ∧ Sign v n d η := by
  obtain ⟨_,h⟩ := local_comparison M faces minim
  exact first_variation M size pos old slack h

theorem equilibrium_at_minimum (M : Indexed D C F v T) (faces : Triangular D v n F)
    (size : 2 ≤ n) (pos : PositiveWeights n w)
    (old : Within n d cap (corners v)) (slack : Slack n d (corners v))
    (minim : LocalMinimum D F v n d cap w) :
    ∃ η, Sign v n d η ∧
      Equilibrium (D ∘ v) n (routedStress C v n w η) ∧
      VisibleStress D C v n (routedStress C v n w η) ∧
      ∀ i j, i < j → j ≤ n → IsSide n i j → d i j < corners v i j →
        0 < routedStress C v n w η i j := by
  obtain ⟨_,h⟩ := local_comparison M faces minim
  obtain ⟨η,e,law,sign,k⟩ := equilibrium M size pos old slack h
  exact ⟨η,sign,e,law,k⟩

theorem angles_and_sides (M : Indexed D C F v T) (faces : Triangular D v n F)
    (size : 2 ≤ n) (pos : PositiveWeights n w)
    (old : Within n d cap (corners v)) (slack : Slack n d (corners v))
    (minim : LocalMinimum D F v n d cap w) :
    (∀ a, ∀ ha : a ≤ n, 0 < cornerAngle M size a ha ∧ cornerAngle M size a ha < Real.pi) ∧
    (∀ i j, i < j → j ≤ n → IsSide n i j → corners v i j = d i j) := by
  obtain ⟨_,h⟩ := local_comparison M faces minim
  obtain ⟨_,e,law,_⟩ := equilibrium M size pos old slack h
  exact ⟨lemma_5_1 M size e law,fun _ _ => tight_sides M size pos old slack h⟩

theorem selected_active (M : Indexed D C F v T) (faces : Triangular D v n F)
    (size : 3 ≤ n) (pos : PositiveWeights n w) (old : Within n d cap (corners v))
    (minim : LocalMinimum D F v n d cap w)
    (selected : Selected n d cap w (corners v) (D (v 0))) : Active n d (corners v) := by
  obtain ⟨_,h⟩ := local_comparison M faces minim
  exact active_of_minimum M size pos old h selected

def UltraBounds (n : ℕ) (d : Moments.Table) :=
  (∀ i ≤ n, ∀ j ≤ n, d i j = d j i) ∧
  (∀ i ≤ n, ∀ j ≤ n, ∀ k ≤ n, d i j ≤ max (d i k) (d k j))

theorem tight_clear (M : Indexed D C F v T) (ultra : UltraBounds n d)
    (old : Within n d cap (corners v)) (lt : i < j) (le : j ≤ n)
    (eq : corners v i j = d i j) : Clear C (v i) (v j) := by
  have hi := lt.le.trans le
  have lower (l : ℕ) (hl : l ≤ n) (r : ℕ) (hr : r ≤ n) (ne : v l ≠ v r) :
      d l r ≤ dist (v l) (v r) := by
    rcases lt_or_gt_of_ne (show l ≠ r from fun e => ne (congrArg v e)) with h|h
    · exact (old l r h hr).1
    rw [ultra.1 l hl r hr,dist_comm]; exact (old r l h hl).1
  intro x hx bt
  obtain ⟨k,hk,rfl⟩ := (M.marks _).mp hx
  have l := lower i hi k hk bt.1.symm
  have r := lower k hk j le bt.2.1
  have p := dist_pos.mpr bt.1.symm
  have q := dist_pos.mpr bt.2.1
  unfold corners at eq
  exact (lt_irrefl (d i j)) ((ultra.2 i hi j le k hk).trans_lt
    (max_lt (by linarith only [eq,l,q,bt.2.2]) (by linarith only [eq,r,p,bt.2.2])))

theorem selected_visible (M : Indexed D C F v T) (faces : Triangular D v n F)
    (size : 3 ≤ n) (pos : PositiveWeights n w) (ultra : UltraBounds n d)
    (old : Within n d cap (corners v)) (minim : LocalMinimum D F v n d cap w)
    (selected : Selected n d cap w (corners v) (D (v 0))) :
    ∃ i j, i+1 < j ∧ j ≤ n ∧ (0 < i ∨ j < n) ∧ corners v i j = d i j ∧
      VisibleDiagonal D C v n i j := by
  obtain ⟨i,j,lt,le,off,eq⟩ := selected_active M faces size pos old minim selected
  unfold IsSide at off
  exact ⟨i,j,by omega,le,by omega,eq,
    (M.visible_iff (by omega) le (by omega)).mpr (tight_clear M ultra old lt le eq)⟩

end UltrametricPotentials.Moments.Vary
