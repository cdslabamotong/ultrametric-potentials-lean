import FlipCriterion
/-! Exact checks. Every quadrilateral in this family is strictly convex
and every old diagonal crosses the same line at its midpoint. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Reduce
open scoped Classical
variable {a b c d i j x y z : Plane} {s t u : ℝ} {w : Plane → ℝ}


namespace Check
def A : Plane := (-1,0)
def B : Plane := (1,0)
def C (r : ℝ) : Plane := (r,1)
def D (r : ℝ) : Plane := (-r,-1)
def I : Plane := (0,1)
def J : Plane := (0,-1)
def W := height I J

theorem convex (r : ℝ) : ConvexQuad A B (C r) (D r) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> norm_num [A,B,C,D,area,Tight.orient] <;> linarith

theorem crossed : Meet I J A B := by
  refine ⟨1/2,by norm_num,1/2,by norm_num,?_⟩
  norm_num [I,J,A,B,point,lin]

theorem costs (r : ℝ) :
    pairCost W A B (C r) (D r) = 8 + 4*|r| ∧
    pairCost W (D r) (C r) A B = 4 + 8*|r| := by
  have p : area A B (C r) = 2 := by norm_num [area,Tight.orient,A,B,C]
  have q : area A (D r) B = 2 := by norm_num [area,Tight.orient,A,B,D]
  have g : area (D r) (C r) A = 2 := by simp only [area,Tight.orient,A,C,D]; ring
  have h : area (D r) B (C r) = 2 := by simp only [area,Tight.orient,B,C,D]; ring
  have f (x : Plane) : W x = 2 * |x.1| := by
    have e : area I J x = 2 * x.1 := by simp only [I,J,area,Tight.orient]; ring
    rw [W,height,e,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  simp only [pairCost,weight,p,q,g,h,f]
  constructor <;> norm_num [A,B,C,D,abs_neg] <;> ring

theorem bend : Downward I J A B (C 0) (D 0) 0 (1/2) 1 := by
  apply first_peak (convex 0).toPairPos <;>
    norm_num [interp,height,area,Tight.orient,A,B,C,D,I,J,point,lin]

theorem decreasing : pairCost W A B (C 0) (D 0) = 8 ∧
    pairCost W (D 0) (C 0) A B = 4 := by
  simpa using costs 0

theorem unchanged : pairCost W A B (C 1) (D 1) = 12 ∧
    pairCost W (D 1) (C 1) A B = 12 := by
  rw [(costs 1).1,(costs 1).2]; norm_num

theorem increasing : pairCost W A B (C 3) (D 3) = 20 ∧
    pairCost W (D 3) (C 3) A B = 28 := by
  rw [(costs 3).1,(costs 3).2]; norm_num

/-- These are actual samples in the two faces in the increasing example. -/
theorem increasing_samples :
    point I J (7/16) ∈ tri A B (C 3) ∧ point I J (1/2) ∈ seg A B ∧
    point I J (9/16) ∈ tri A (D 3) B ∧
    slope (interp W A B (C 3)) I J (7/16) (1/2) <
      slope (interp W A (D 3) B) I J (1/2) (9/16) := by
  rw [tri_test (convex 3).abc,tri_test (convex 3).adb]
  refine ⟨?_,⟨1/2,by norm_num,?_⟩,?_,?_⟩ <;>
    norm_num [slope,interp,W,height,area,Tight.orient,A,B,C,D,I,J,point,lin]

end Check
end UltrametricPotentials.Moments.Flip
