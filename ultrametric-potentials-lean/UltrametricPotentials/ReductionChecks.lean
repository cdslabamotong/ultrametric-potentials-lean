import DiskReduction
/-! Extreme cases of the perimeter argument and a shared slack seam. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Reduce
open Intrinsic Perturb Vary
open scoped Classical
variable {a b c d x y : Plane} {t s : ℝ} {Y : Type*} [MetricSpace Y] {f g : Plane → Y}

namespace Check

def A : Plane := (0,0)
def B : Plane := (4,0)
def C : Plane := (2,0)

theorem mid : C ∈ seg A B :=
  ⟨1/2,by norm_num,by norm_num [C,A,B,point,lin]⟩

theorem axis_length (s t : ℝ) : length (s,0) (t,0) = |s-t| := by
  simp [length,distSq,Real.sqrt_sq_eq_abs]

/-- Both flattened faces have the same middle point. The new diagonal
has length zero and the mass still drops by eight. -/
theorem collapsed_diagonal :
    length C C = 0 ∧
    charge A B C + charge A C B - (charge C C A + charge C B C) = 8 := by
  rw [len_zero,flat_drop mid mid,len_zero]
  simp only [A,B,axis_length]; norm_num

/-- Flipping an arbitrary degenerate face can increase mass. D lies
beyond the far endpoint, contradicting the longest-edge condition. -/
theorem nonmaximal_edge :
    let D : Plane := (9,0)
    charge D C A + charge D B C = charge A B C + charge A D B + 6 := by
  dsimp only
  simp only [charge,A,B,C,area,Tight.orient,axis_length]
  norm_num

theorem positive_neighbor :
    let D : Plane := (0,-3)
    charge A B C + charge A D B - (charge D C A + charge D B C) = 8 := by
  have e := positive_drop (d:=(0,-3)) mid (t:=1/2) (by norm_num)
    (by norm_num [A,B,C,point,lin]) (by norm_num [A,B,area,Tight.orient])
  rw [show 2 * length A B = 8 from by simp only [A,B,axis_length]; norm_num] at e
  exact e

/-- A pentagon with one collapsed side and two surviving triangles
reduces to a quadrilateral with one shared side trace. -/
theorem pentagon {p : ℕ → Plane} {v : ℕ → Y} {k : ℝ} (z : p 0 = p 1) (e : v 0 = v 1) :
    let L : Arm ℕ := .fork .side 2 .side
    let R : Arm ℕ := .fork .side 4 .side
    Solves p k (Ends p v) (focus 0 1 3 .side L R) ↔ Solves p k (Ends p v) ⟨0,3,L,R⟩ :=
  merge_iff z e

end Check

end UltrametricPotentials.Moments.Reduce
