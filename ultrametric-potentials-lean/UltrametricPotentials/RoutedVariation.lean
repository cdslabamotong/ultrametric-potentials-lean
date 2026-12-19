import StressVariation
import ConvexRoutes
import FirstVariation

/-!
# Variation with the actual coefficients of the route sum

Once the corners form a convex polygon every route has a single piece.
The side multipliers disappear when comparing equal side lengths.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments
open Intrinsic Finset
variable {n i j : ℕ} {X : Type*} [MetricSpace X] {C : Finset X}
  {v : ℕ → X} {F : Finset (Set X)} {D : X → Plane} {T : Triangulation (D ∘ v) n}
  {σ w η : Table} {a b x y : X} {q : ℕ → Plane}

theorem Clear.identify (h : Clear C a b) (hx : x ∈ C) (hy : y ∈ C)
    (ne : x ≠ y) (eq : dist a b = dist a x + dist x y + dist y b) : x = a ∧ y = b := by
  have pos := dist_pos.mpr ne
  have xa : x = a := by
    by_contra bad
    have xb : x ≠ b := by
      intro same; subst x
      linarith only [eq,pos,dist_nonneg (x:=y) (y:=b)]
    exact h x hx ⟨bad,xb,le_antisymm (dist_triangle a x b)
      (by linarith only [eq,dist_triangle x y b])⟩
  subst x
  refine ⟨rfl,?_⟩
  by_contra bad
  rw [dist_self,zero_add] at eq
  exact h y hy ⟨ne.symm,bad,eq⟩

namespace Indexed
variable (M : Indexed D C F v T)
include M

theorem tau_single (size : 2 ≤ n) (e : Equilibrium (D ∘ v) n σ)
    (law : DiagonalLaw C v n σ) (ij : i < j) (jn : j ≤ n) :
    tau C v n w i j = w i j := by
  have im : v i ∈ C := (M.marks _).mpr ⟨i,ij.le.trans jn,rfl⟩
  have jm : v j ∈ C := (M.marks _).mpr ⟨j,jn,rfl⟩
  unfold tau
  rw [sum_eq_single_of_mem (i,j) (mem_pairs.mpr ⟨ij,jn⟩)]
  · exact own_coefficient M ij jn (M.corners_clear size e law (ij.le.trans jn) jn ij.ne)
  intro uv huv other
  obtain ⟨lt,le⟩ := mem_pairs.mp huv
  have clear := M.corners_clear size e law (lt.le.trans le) le lt.ne
  unfold coefficient
  split
  · rename_i piece
    have ne := piece.2.1
    rcases piece.2.2 with eq|eq
    · obtain ⟨x,y⟩ := clear.identify im jm ne eq
      exact (other (Prod.ext (M.distinct _ (lt.le.trans le) _ (ij.le.trans jn) x.symm)
        (M.distinct _ le _ jn y.symm))).elim
    · obtain ⟨x,y⟩ := clear.identify jm im ne.symm eq
      have f := M.distinct _ jn _ (lt.le.trans le) x
      have g := M.distinct _ (ij.le.trans jn) _ le y
      omega
  · rfl

theorem routed_agrees (size : 2 ≤ n) (e : Equilibrium (D ∘ v) n (routedStress C v n w η))
    (pos : PositiveWeights n w) : AgreesOnDiagonals n (routedStress C v n w η) w := by
  intro i j gap le inside
  have ij : i < j := by omega
  have off : ¬ (i+1 = j ∨ (i = 0 ∧ j = n)) := by omega
  simp only [routedStress,min_eq_left ij.le,max_eq_right ij.le,if_neg off,sub_zero]
  exact M.tau_single size e (routed_law M pos η) ij le

theorem intrinsic_energy (size : 2 ≤ n) (e : Equilibrium (D ∘ v) n σ)
    (law : DiagonalLaw C v n σ) (w : Table) :
    (∑ ij ∈ pairs n, w ij.1 ij.2 * dist (v ij.1) (v ij.2)^2) =
      weightedEnergy n w (D ∘ v) := by
  apply sum_congr rfl
  intro ij hij
  obtain ⟨lt,le⟩ := mem_pairs.mp hij
  exact congrArg (fun r => w ij.1 ij.2 * r)
    (show distSq (D (v ij.1)) (D (v ij.2)) = _ from
      M.corners_straight size e law (lt.le.trans le) le lt.ne).symm

end Indexed

/-- Apply the result directly to positive pair weights and the first
variation of the frozen routes. -/
theorem routed_energy_le (M : Indexed D C F v T) (size : 2 ≤ n)
    (pos : PositiveWeights n w) (h : Stationary (D ∘ v) n (routedStress C v n w η))
    (fix : FixedSides n (D ∘ v) q) :
    weightedEnergy n w q ≤ ∑ ij ∈ pairs n, w ij.1 ij.2 * dist (v ij.1) (v ij.2)^2 := by
  have e := h.equilibrium (fun i _ j _ => routed_symm η i j)
  have law := routed_law M pos η
  rw [M.intrinsic_energy size e law w]
  exact energy_le (M.strict_polygon size e law) e law.nonneg fix (M.routed_agrees size e pos)

theorem routed_energy_eq_iff (M : Indexed D C F v T) (size : 2 ≤ n)
    (pos : PositiveWeights n w) (h : Stationary (D ∘ v) n (routedStress C v n w η))
    (fix : FixedSides n (D ∘ v) q) :
    weightedEnergy n w q = weightedEnergy n w (D ∘ v) ↔
      AffineOnVertices (D ∘ v) n (dx (D ∘ v) q) ∧ AffineOnVertices (D ∘ v) n (dy (D ∘ v) q) := by
  have e := h.equilibrium (fun i _ j _ => routed_symm η i j)
  have law := routed_law M pos η
  have agree := M.routed_agrees size e pos
  apply energy_eq_iff (M.strict_polygon size e law) e law.nonneg fix agree
  by_cases tri : n = 2
  · exact Or.inl tri
  right
  rw [agree 1 n (by omega) le_rfl (Or.inl (by decide))]
  exact pos 1 n size le_rfl

end UltrametricPotentials.Moments
