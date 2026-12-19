import OverlapCheck
import Mathlib.Tactic.FinCases

/-! A disk of six equilateral faces with the two extreme rays left separate.
Vertices are 0 (the omitted corner) and 1 through 7 (the rim). -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace UltrametricPotentials.Moments.FanSix
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {i j k : ℕ} {x y : Node} {s : ℝ}

def r := Real.sqrt 3
theorem r2 : r^2 = 3 := Real.sq_sqrt (by norm_num)
theorem rp : 0 < r := Real.sqrt_pos.mpr (by norm_num)

def src : Config
  | 1 => (1,0)
  | 2 => (1/2,r/2)
  | 3 => (-1/2,r/2)
  | 4 => (-1,0)
  | 5 => (-1/2,-r/2)
  | 6 => (1/2,-r/2)
  | 7 => (1,0)
  | _ => (0,0)

theorem face_data (lo : 0 < k) (hi : k < 7) :
    area (src 0) (src k) (src (k+1)) = r/2 ∧
    Intrinsic.sq (src k) = 1 ∧ Intrinsic.sq (src (k+1)) = 1 ∧ dot (src k) (src (k+1)) = 1/2 := by
  have h : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [src,area,Tight.orient,Intrinsic.sq,dot]
  all_goals (repeat' apply And.intro) <;> nlinarith only [r2]

theorem positive : PositiveFan src 7 :=
  ⟨by decide, fun k lo hi => (face_data lo hi).1.symm ▸ half_pos rp⟩

def X : Model 7 := ⟨fanPattern (by decide),src,fan_strict positive⟩

theorem six_faces : X.faces.card = 6 := by
  rw [X.face_count]
  exact (fan_count 7).trans (by decide)

theorem distinct_ends :
    X.dev (X.mark 1) = X.dev (X.mark 7) ∧ X.mark 1 ≠ X.mark 7 := by
  constructor
  · rw [X.dev_mark (by decide : 1 ≤ 7), X.dev_mark (by decide : 7 ≤ 7)]
    rfl
  · exact fun h => (by decide : 1 ≠ 7) (X.distinct (by decide) (by decide) h)

theorem in_face_node (lo : 0 < k) (h : InFace k x) :
    x = node3 0 k (k+1) (x k) (x (k+1)) := by
  funext l
  by_cases a : l = 0
  · subst l
    simp [node3,corner,lo.ne]
    linarith only [h.2.1]
  by_cases b : l = k
  · subst l
    simp [node3,corner,a]
  by_cases c : l = k+1
  · subst l
    simp [node3,corner]
  simp [node3,corner,a,b,c,h.2.2 l a b c]

theorem on_face (p : Config) (lo : 0 < k) (hi : k < 7) (h : InFace k x) :
    position p 7 x = mix3 (p 0) (p k) (p (k+1)) (x k) (x (k+1)) :=
  (congrArg (position p 7) (in_face_node lo h)).trans
    (node_place p (Nat.zero_le _) hi.le hi _ _)

theorem face_sq (lo : 0 < k) (hi : k < 7) (hx : InFace k x) (hy : InFace k y) :
    distSq (position src 7 x) (position src 7 y) =
      (y k-x k)^2+(y k-x k)*(y (k+1)-x (k+1))+(y (k+1)-x (k+1))^2 := by
  rw [on_face src lo hi hx,on_face src lo hi hy]
  have h : distSq (mix3 (src 0) (src k) (src (k+1)) (x k) (x (k+1)))
        (mix3 (src 0) (src k) (src (k+1)) (y k) (y (k+1))) =
      Intrinsic.sq (lin (y k-x k) (y (k+1)-x (k+1)) (src k) (src (k+1))) := by
    rw [show src 0 = (0,0) from rfl]
    simp only [distSq,mix3,Intrinsic.sq,lin,dot]
    ring
  obtain ⟨_,u,v,w⟩ := face_data lo hi
  rw [h,sq_lin,u,v,w]
  ring

theorem radial_unit (lo : 0 < i) (hi : i ≤ 7) : dist (X.mark 0) (X.mark i) = 1 := by
  obtain ⟨k,hk,kn,mem⟩ : ∃ k, 0 < k ∧ k < 7 ∧ (i=k ∨ i=k+1) := by
    by_cases h : i=7
    · exact ⟨6,by decide,by decide,Or.inr h⟩
    exact ⟨i,lo,by omega,Or.inl rfl⟩
  have ha : fanFace k ∈ X.pattern.faces := mem_image_of_mem fanFace (mem_Ico.mpr ⟨hk,kn⟩)
  have h0 : X.mark 0 ∈ X.tile (fanFace k) := (X.mark_tile (by decide : 0 ≤ 7)).mpr (by simp [fanFace])
  have h1 : X.mark i ∈ X.tile (fanFace k) := (X.mark_tile hi).mpr (by simp [fanFace,mem])
  rw [X.tile_dist ha h0 h1,X.dev_mark (by decide : 0 ≤ 7),X.dev_mark hi]
  change length (src 0) (src i) = 1
  have hi' : Intrinsic.sq (src i) = 1 := by
    rcases mem with rfl|rfl
    · exact (face_data hk kn).2.1
    · exact (face_data hk kn).2.2.1
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) zero_le_one).mp
  change length _ _ ^ 2 = _
  rw [length_sq,dist_formula,hi',show src 0 = (0,0) from rfl]
  simp [Intrinsic.sq,dot]

theorem rim_unit (lo : 0 < k) (hi : k < 7) : dist (X.mark k) (X.mark (k+1)) = 1 := by
  have ha : fanFace k ∈ X.pattern.faces := mem_image_of_mem fanFace (mem_Ico.mpr ⟨lo,hi⟩)
  have h0 : X.mark k ∈ X.tile (fanFace k) := (X.mark_tile hi.le).mpr (by simp [fanFace])
  have h1 : X.mark (k+1) ∈ X.tile (fanFace k) := (X.mark_tile hi).mpr (by simp [fanFace])
  rw [X.tile_dist ha h0 h1,X.dev_mark hi.le,X.dev_mark hi]
  change length (src k) (src (k+1)) = 1
  obtain ⟨_,u,v,w⟩ := face_data lo hi
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) zero_le_one).mp
  change length _ _ ^ 2 = _
  rw [length_sq,dist_formula,u,v,w]
  norm_num

end UltrametricPotentials.Moments.FanSix
