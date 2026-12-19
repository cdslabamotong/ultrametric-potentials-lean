import FanCollapse

/-!
# A two-face equality example

At one placement both triangles are points. At the other they are
segments whose common edge has collapsed to their shared left endpoint.
Corners 1 and 3 develop to the same right endpoint but remain distance
four apart intrinsically. Each corner has moved one unit.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Collapse
open Finset Perturb Vary Filter Topology
open scoped Classical
variable {X : Type*} {F : Finset (Set X)} {D E : X → Plane} {a b c : X}
  {k n i j : ℕ} {s t ε : ℝ} {p q : Config}
variable {K : Faces}

namespace Example

def flat : Config := fun i => (if i = 1 ∨ i = 3 then 1 else -1, 0)
def origin : Config := fun _ => (0,0)
def test (x : Node) := 2*(x 3 - x 1)

theorem displacement : maxMove 3 origin flat = 1 := by
  have step (i : ℕ) : length (origin i) (flat i) = 1 := by
    unfold length distSq origin flat
    split <;> norm_num
  exact le_antisymm (maxMove_le (fun i _ => (step i).le))
    ((step 0).symm.le.trans (le_maxMove _ _ (by decide)))

theorem zero_fan : fanDist origin 3 1 3 = 0 := by
  have a := face_step (n:=3) origin (k:=1) (by decide) (by decide)
    (corner_face (i:=1) (by decide) (by simp)) (corner_face (i:=0) (by decide) (by simp))
  have b := face_step (n:=3) origin (k:=2) (by decide) (by decide)
    (corner_face (i:=0) (by decide) (by simp)) (corner_face (i:=3) (by decide) (by norm_num))
  have w := a.append b
  have z : Walk origin 3 (corner 1) (corner 3) 0 := by
    simpa [origin,position,length,distSq] using w
  exact (realized (by decide) (by decide) (by simpa [lengths,length,distSq,origin] using z)).trans
    (by simp [lengths,length,origin,distSq])

theorem first_coordinate (x : Node) (h : InFace 1 x) :
    (position flat 3 x).1 = -test x - 1 := by
  have z := h.2.2 3 (by decide) (by decide) (by decide)
  have eq : x 0+x 1+x 2 = 1 := h.2.1
  norm_num [position,vertices,sum_range_succ,flat,test]
  linarith only [z,eq]

theorem second_coordinate (x : Node) (h : InFace 2 x) :
    (position flat 3 x).1 = test x - 1 := by
  have z := h.2.2 1 (by decide) (by decide) (by decide)
  have eq : x 0+x 2+x 3 = 1 := h.2.1
  norm_num [position,vertices,sum_range_succ,flat,test]
  linarith only [z,eq]

theorem step_bound {x y : Node} (hk : 0 < k) (kn : k < 3)
    (hx : InFace k x) (hy : InFace k y) :
    test y - test x ≤ length (position flat 3 x) (position flat 3 y) := by
  have proj (a b : Plane) : |a.1-b.1| ≤ length a b := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    change _ ≤ length a b ^ 2
    rw [length_sq,sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have bound := proj (position flat 3 x) (position flat 3 y)
  rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
  · rw [first_coordinate x hx,first_coordinate y hy,abs_le] at bound
    linarith only [bound.2]
  rw [second_coordinate x hx,second_coordinate y hy,abs_le] at bound
  linarith only [bound.1]

theorem test_lower {x y : Node} (w : Walk flat 3 x y s) : test y - test x ≤ s := by
  induction w with
  | start => simp
  | step _ h k u v ih => linarith only [ih,step_bound h k u v]

theorem distance_four : fanDist flat 3 1 3 = 4 := by
  have bound := fan_bound (n:=3) (i:=1) (j:=3) (by decide) origin flat (by decide) (by decide)
  rw [displacement,zero_fan] at bound
  norm_num [abs_le] at bound
  apply le_antisymm
  · linarith
  have conn := (fan_boundary (n:=3) (by decide)).join
    ((fan_boundary (n:=3) (by decide)).corner_in (i:=1) (by decide))
    ((fan_boundary (n:=3) (by decide)).corner_in (i:=3) (by decide))
  obtain ⟨s,w⟩ := conn (position flat 3)
  apply le_csInf (show {r | Walk flat 3 (corner 1) (corner 3) r}.Nonempty from
    ⟨s,fan_steps.mp w⟩)
  intro r h
  have lower := test_lower (show Walk flat 3 (corner 1) (corner 3) r from h)
  norm_num [test,corner] at lower
  exact lower

theorem equality_case :
    flat 1 = flat 3 ∧ maxMove 3 origin flat = 1 ∧ (fanFaces 3).card = 2 ∧
    |cornerDist (fanFaces 3) 3 origin 1 3 - cornerDist (fanFaces 3) 3 flat 1 3|
      = 2*((fanFaces 3).card:ℝ)*maxMove 3 origin flat := by
  simp only [fan_distance_eq,zero_fan,distance_four,displacement,fan_count]
  norm_num [flat]

end Example

end UltrametricPotentials.Moments.Collapse
