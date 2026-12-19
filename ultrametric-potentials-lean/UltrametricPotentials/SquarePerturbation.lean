import MinimumContradiction
import RhombusCheck

/-!
# Exact reconstruction on a unit square

Use t = 10/13 and unit lower bounds and side caps. The result is
the rhombus from the stress comparison, rotated to keep 03 fixed.
This calculation checks the particular step directly.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Perturb.Example
open SquareCheck

def test (i : ℕ) : Plane :=
  ((12/13)*(points i).1,(points i).2 - (5/13)*(points i).1)

theorem root_ratio : Real.sqrt 144 / Real.sqrt 169 = 12/13 := by
  have a : Real.sqrt 144 = 12 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have b : Real.sqrt 169 = 13 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [a,b]

theorem tip_value : tip points (10/13) = (12/13,8/13) := by
  norm_num [tip,points,rebuild,inFrame,proj,disc,distSq,signedRoot,area,Tight.orient]
  exact root_ratio

theorem ear_value : ear points (10/13) = (12/13,-5/13) := by
  rw [ear,tip_value]
  norm_num [points,rebuild,inFrame,proj,disc,distSq,signedRoot,area,Tight.orient]
  rw [root_ratio]
  norm_num

theorem moved : move points (10/13) = test := by
  funext i
  by_cases a : i = 1
  · subst i
    change ear points (10/13) = test 1
    rw [ear_value]
    norm_num [test,points]
  by_cases b : i = 2
  · subst i
    change tip points (10/13) = test 2
    rw [tip_value]
    norm_num [test,points]
  rw [fixed _ _ i a b]
  simp [test,points,a,b]

theorem same_lengths (i j : ℕ) : distSq (test i) (test j) = distSq (rhombus i) (rhombus j) := by
  simp only [test,rhombus,distSq]
  ring

theorem convex : PositivePolygon test 3 := by
  obtain ⟨size,d,h⟩ := polygon
  have dpos : 0 < d := by
    have k := h 0 (by decide) 1 (by decide) (Or.inl rfl) 2 (by decide) (by decide) (by decide)
    norm_num [points,area,Tight.orient] at k
    exact k
  refine ⟨size,?_⟩
  intro a ha b hb adj c hc ca cb
  have id : area (test a) (test b) (test c) = (12/13)*area (points a) (points b) (points c) := by
    simp only [test,area,Tight.orient]; ring
  rw [id]
  exact mul_pos (by norm_num) (pos_of_mul_pos_right (h a ha b hb adj c hc ca cb) dpos.le)

theorem distances (i j : ℕ) (lt : i < j) (le : j ≤ 3) :
    (IsSide 3 i j → fanDist test 3 i j = 1) ∧
    (¬ IsSide 3 i j → 1 < fanDist test 3 i j) := by
  rw [convex.fan_distance (lt.le.trans le) le,lengths,length,same_lengths]
  unfold IsSide
  constructor
  · intro side
    rw [preserves_sides i j lt le side]
    have h : (i=0 ∧ j=1) ∨ (i=1 ∧ j=2) ∨ (i=2 ∧ j=3) ∨ (i=0 ∧ j=3) := by omega
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [points,distSq]
  · intro other
    have h : (i=0 ∧ j=2) ∨ (i=1 ∧ j=3) := by omega
    have longer : 1 < distSq (rhombus i) (rhombus j) := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [diagonal_lengths.2.2.1]; norm_num
      · rw [diagonal_lengths.2.2.2]; norm_num
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one longer

theorem exact_competitor :
    let q := move points (10/13)
    FeasibleFan 3 unitWeights unitWeights q ∧ Slack 3 unitWeights (fanDist q 3) ∧
    fanDist q 3 0 2 ^ 2 = 16/13 ∧ fanDist q 3 1 3 ^ 2 = 36/13 ∧
    objective 3 unitWeights (fanDist q 3) = weightedEnergy 3 unitWeights points := by
  dsimp only
  rw [moved]
  refine ⟨⟨convex.is_fan,?_⟩,fun i j lt le => (distances i j lt le).2,?_,?_,?_⟩
  · intro i j lt le
    obtain ⟨side,diag⟩ := distances i j lt le
    by_cases h : IsSide 3 i j
    · rw [side h]; exact ⟨le_rfl,fun _ => le_rfl⟩
    exact ⟨(diag h).le,fun e => (h e).elim⟩
  · rw [convex.fan_squared (by decide) (by decide),same_lengths,diagonal_lengths.2.2.1]
  · rw [convex.fan_squared (by decide) (by decide),same_lengths,diagonal_lengths.2.2.2]
  · rw [convex.energy,← equal_energy]
    apply Finset.sum_congr rfl
    intro ij _
    rw [same_lengths]

end UltrametricPotentials.Moments.Perturb.Example
