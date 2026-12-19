import EligibleChecks
import HullProjection
import TransportExcess

/-! Section 6.3. The two explicit rhombi and the average of their
piecewise barycentric coordinates. Indices 0,1,2,3 denote A,B,C,D. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace UltrametricPotentials.SquareMixture
open EligibleExamples Hull Moments.Flip Finset

def G (a : ℝ) (x : Plane) : Plane :=
  (x.1 + a*x.2/2, Real.sqrt 3*x.2/2)

theorem product_isometry (x y : Plane) :
    (distSq (G 1 x) (G 1 y) + distSq (G (-1) x) (G (-1) y))/2 = distSq x y := by
  simp only [distSq,G]
  ring_nf
  norm_num [Real.sq_sqrt]
  ring

theorem diagonals :
    distSq (G 1 (square 0)) (G 1 (square 2)) = 3 ∧
    distSq (G 1 (square 1)) (G 1 (square 3)) = 1 ∧
    distSq (G (-1) (square 0)) (G (-1) (square 2)) = 1 ∧
    distSq (G (-1) (square 1)) (G (-1) (square 3)) = 3 := by
  norm_num [distSq,G,square,three,div_pow,Real.sq_sqrt]

theorem sides_unit (a : ℝ) (ha : a^2 = 1) :
    distSq (G a (square 0)) (G a (square 1)) = 1 ∧
    distSq (G a (square 1)) (G a (square 2)) = 1 ∧
    distSq (G a (square 2)) (G a (square 3)) = 1 ∧
    distSq (G a (square 3)) (G a (square 0)) = 1 := by
  norm_num [distSq,G,square,three,div_pow,Real.sq_sqrt,ha]

theorem bottlenecks {b : Table 4} (hb : IsBottleneck square b) (i j : Fin 4) (ne : i ≠ j) :
    b i j = 1 := by
  have low : 1 ≤ (b i j)^2 := by
    obtain ⟨x,y,hx,hy,le⟩ := EligibleGraph.exit_step (P:=fun k => i = k) (hb.attained i j) rfl ne
    have diff : x ≠ y := fun e => hy (hx.trans e)
    apply le_trans _ le
    fin_cases x <;> fin_cases y <;> norm_num [distSq,square,three] at diff ⊢
  have u := hb.toUltra square_inj
  have side (x y : Fin 4) (h : distSq (square x) (square y) = 1) : b x y ≤ 1 :=
    (sq_le_sq₀ (hb.nonneg x y) zero_le_one).mp (by simpa [h] using hb.direct x y)
  have a := side 0 1 (by norm_num [distSq,square])
  have c := side 1 2 (by norm_num [distSq,square])
  have d := side 2 3 (by norm_num [distSq,square,three])
  have e := side 3 0 (by norm_num [distSq,square,three])
  have f := (u.tri 0 1 2).trans (max_le a c)
  have g := (u.tri 1 2 3).trans (max_le c d)
  have hi : b i j ≤ 1 := by
    fin_cases i <;> fin_cases j <;> first | assumption | (rw [u.symm]; assumption) | (rw [u.diag]; norm_num)
  exact le_antisymm hi ((sq_le_sq₀ zero_le_one (hb.nonneg i j)).mp (by simpa using low))

def bary (x : Plane) (r : ℝ) : Weights 4 :=
  ![1-x.1-x.2+r, x.1-r, r, x.2-r]

def plus (x : Plane) := bary x (max 0 (x.1+x.2-1))
def minus (x : Plane) := bary x (min x.1 x.2)
def mix (x : Plane) : Weights 4 := fun i => (plus x i + minus x i)/2

theorem barycentric (a : ℝ) (x : Plane) (r : ℝ) :
    (∑ i, bary x r i) = 1 ∧
    (∑ i, bary x r i • G a (square i)) = G a x := by
  constructor
  · simp [Fin.sum_univ_four,bary]; ring
  rw [Fin.sum_univ_four]
  ext <;> simp [G,bary,square,three] <;> ring

theorem supports (x : Plane) :
    (plus x 0 = 0 ∨ plus x 2 = 0) ∧ (minus x 1 = 0 ∨ minus x 3 = 0) := by
  change (1-x.1-x.2+max 0 (x.1+x.2-1) = 0 ∨ max 0 (x.1+x.2-1) = 0) ∧
    (x.1-min x.1 x.2 = 0 ∨ x.2-min x.1 x.2 = 0)
  rcases max_choice (0:ℝ) (x.1+x.2-1) with h|h <;>
    rcases min_choice x.1 x.2 with g|g <;> rw [h,g] <;> constructor <;>
    first | left; ring1 | right; ring1

theorem box : region square ⊆ (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) := by
  refine convexHull_min ?_ ((convex_Icc _ _).prod (convex_Icc _ _))
  rintro _ ⟨i,rfl⟩
  change (0 ≤ (square i).1 ∧ (square i).1 ≤ 1) ∧ (0 ≤ (square i).2 ∧ (square i).2 ≤ 1)
  fin_cases i <;> norm_num [square,three]

theorem probability (x : Plane) (hx : x ∈ region square) :
    Transport.Probability (plus x) ∧ Transport.Probability (minus x) := by
  obtain ⟨⟨l,r⟩,⟨s,t⟩⟩ := box hx
  have good (z : ℝ) (a : 0 ≤ z) (b : z ≤ x.1) (c : z ≤ x.2) (d : x.1+x.2-1 ≤ z) :
      Transport.Probability (bary x z) := by
    refine ⟨?_,(barycentric 1 x z).1⟩
    intro i
    fin_cases i
    · change 0 ≤ 1-x.1-x.2+z; linarith
    · exact sub_nonneg.mpr b
    · exact a
    · exact sub_nonneg.mpr c
  exact ⟨good _ (le_max_left _ _) (max_le l (by linarith)) (max_le s (by linarith))
    (le_max_right _ _), good _ (le_min l s) (min_le_left _ _) (min_le_right _ _)
    (le_min (by linarith) (by linarith))⟩

theorem total (x : Plane) : ∑ i, mix x i = 1 := by
  simp [Fin.sum_univ_four,mix,plus,minus,bary]
  ring

theorem center :
    plus (1/2,1/2) = ![0,1/2,0,1/2] ∧ minus (1/2,1/2) = ![1/2,0,1/2,0] ∧
    ∀ i, mix (1/2,1/2) i = 1/4 := by
  refine ⟨?_,?_,?_⟩
  · funext i; fin_cases i <;> norm_num [plus,bary]
  · funext i; fin_cases i <;> norm_num [minus,bary]
  intro i; fin_cases i <;> norm_num [mix,plus,minus,bary]

end UltrametricPotentials.SquareMixture
