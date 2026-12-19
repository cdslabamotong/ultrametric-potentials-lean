import TightTriangle

/-!
# Equilateral sharpness

The candidate maps in the lower-bound argument need only interpolate the
base, take the prescribed value at the apex, and satisfy the norm estimate
on this triangle. They need not be affine in its interior. The upper bound
is achieved by the full barycentric solution of the triangle problem.
-/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Tight.Equilateral
open Finset

def unit : Table 3 := fun i j => if i = j then 0 else 1

theorem ultra : PositiveUltra unit := by
  constructor
  · intro i
    simp [unit]
  · intro i j h
    simp [unit, h]
  · intro i j
    simp [unit, eq_comm]
  · intro i j k
    by_cases h : i = j
    · subst j
      exact le_max_right _ _
    · refine le_trans ?_ (le_max_left _ _)
      unfold unit
      rw [if_neg h]
      split <;> norm_num

def left : Corner 3 := ⟨(0,0), 0⟩
def right : Corner 3 := ⟨(1,0), 1⟩
def apex (r : ℝ) : Corner 3 := ⟨(1 / 2, r / 2), 2⟩
def mid : Plane := interpolate left.pt right.pt (1 / 2)

def singletonCut : Cut 3 :=
  ⟨{2}, singleton_nonempty _, ⟨0, mem_compl.mpr (by decide)⟩⟩

theorem tight_face {r : ℝ} (hr : r ^ 2 = 3) : Face unit left right (apex r) := by
  have ab : unit left.idx right.idx = 1 := if_neg (by decide)
  have ac : unit left.idx (apex r).idx = 1 := if_neg (by change (0 : Fin 3) ≠ 2; decide)
  have bc : unit right.idx (apex r).idx = 1 := if_neg (by change (1 : Fin 3) ≠ 2; decide)
  simp only [Face, Edge, ab, ac, bc]
  norm_num [left, right, apex, distSq]
  linarith

theorem apex_inside (r : ℝ) : inTriangle left right (apex r) (apex r).pt := by
  exact ⟨0, 1, le_rfl, by norm_num, by norm_num, by simp [place]⟩

theorem mid_inside (r : ℝ) : inTriangle left right (apex r) mid := by
  refine ⟨1/2, 0, by norm_num, le_rfl, by norm_num, ?_⟩
  simp [place, mid, interpolate]

theorem altitude {r : ℝ} (hr : 0 ≤ r) : euclidean (apex r).pt mid = r / 2 := by
  obtain ⟨hn, he⟩ := euclidean_spec (apex r).pt mid
  apply (sq_eq_sq₀ hn (div_nonneg hr (by norm_num))).mp
  rw [he]
  simp only [distSq, apex, mid, interpolate, left, right]
  ring

theorem first_unit (i : Fin 3) {S : Finset (Fin 3)} (hs : S.Nonempty) (hi : i ∉ S) :
    nearest unit i S hs = 1 := by
  obtain ⟨j, hj, e⟩ := nearest_mem unit i hs
  have h : i ≠ j := fun eq => hi (eq.symm ▸ hj)
  rw [← e, unit, if_neg h]

theorem cut_in {i : Fin 3} (hi : i ∈ singletonCut.side) :
    signed unit singletonCut i = 1 / 2 := by
  have h : i ∉ singletonCut.sideᶜ := fun h => (mem_compl.mp h) hi
  rw [signed_in unit hi, first_unit i singletonCut.outside h]

theorem cut_out {i : Fin 3} (hi : i ∉ singletonCut.side) :
    signed unit singletonCut i = -1 / 2 := by
  rw [signed_out unit hi, first_unit i singletonCut.inside hi]

/-- The cut oscillation between the apex and base midpoint is forced to be
one for every candidate with the required trace and apex value. -/
theorem oscillation {r : ℝ} {φ : Coordinates 3}
    (ha : φ (apex r).pt = vertex (apex r).idx) (ht : Trace φ left right) :
    potential unit φ singletonCut (apex r).pt - potential unit φ singletonCut mid = 1 := by
  have h₁ : φ (apex r).pt = mix left right (apex r) 0 1 := by
    rw [ha]
    funext i
    simp [mix]
  have h₂ : φ mid = mix left right (apex r) (1/2) 0 := by
    funext i
    rw [mid, ht (1/2) (by norm_num) (by norm_num)]
    simp [mix]
  change pairing (signed unit singletonCut) (φ (apex r).pt) -
    pairing (signed unit singletonCut) (φ mid) = 1
  rw [h₁, h₂, pair_mix, pair_mix,
    cut_in (i := (apex r).idx) (by change (2 : Fin 3) ∈ singletonCut.side; decide),
    cut_out (i := left.idx) (by decide), cut_out (i := right.idx) (by decide)]
  norm_num

/-- Even just these two boundary conditions force the optimal constant. -/
def constants (r : ℝ) : Set ℝ :=
  {K | ∃ φ : Coordinates 3, φ (apex r).pt = vertex (apex r).idx ∧ Trace φ left right ∧
    ∀ x y, inTriangle left right (apex r) x → inTriangle left right (apex r) y →
      cutNorm unit (φ x - φ y) ≤ K * euclidean x y}

theorem sharp_constant {r : ℝ} (hr : 0 ≤ r) (he : r ^ 2 = 3) :
    IsLeast (constants r) (2 / r) := by
  have sol := tight_triangle ultra (tight_face he)
  constructor
  · exact ⟨barycentric left right (apex r), sol.vertices.2.2, sol.sides.1,
      fun x y _ _ => sol.norm r hr he x y⟩
  · rintro K ⟨φ, ha, ht, hK⟩
    have h := (le_cutNorm (by decide : 2 ≤ 3) unit (φ (apex r).pt - φ mid) singletonCut).trans
      (hK _ _ (apex_inside r) (mid_inside r))
    rw [← potential_difference, oscillation ha ht, abs_one, altitude hr] at h
    have pos : 0 < r := by
      apply lt_of_le_of_ne hr
      intro e
      rw [← e] at he
      norm_num at he
    exact (div_le_iff₀ pos).mpr (by linarith only [h])

/-- The example is inhabited, with no assumption about the existence of a root. -/
theorem sharp_example :
    ∃ r : ℝ, 0 ≤ r ∧ r ^ 2 = 3 ∧ Face unit left right (apex r) ∧
      IsLeast (constants r) (2 / r) := by
  obtain ⟨r, hr, he⟩ := nonnegative_root 3 (by norm_num)
  exact ⟨r, hr, he, tight_face he, sharp_constant hr he⟩

end UltrametricPotentials.Tight.Equilateral
