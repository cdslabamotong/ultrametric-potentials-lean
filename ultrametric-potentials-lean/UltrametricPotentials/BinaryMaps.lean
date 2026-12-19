import BinaryEdges
/-! Nonconstant witnesses for testing the gluing theorem on a disk with two labels. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j k l m r a b : ℕ} {M : Model n} {H : Pattern n} {p : Config}
  {A B C : Arm (Fin (n+1))} {L R : Faces} {I J : Finset ℕ}
namespace TwoLabel
variable {lab : Fin (n+1) → Fin 2}

def vector (t : ℝ) : MassVector unitLabels :=
  MassVector.blend (MassVector.atom unitLabels 0) (MassVector.atom unitLabels 1) t

theorem vector_bit (k : Fin 2) : vector (bit k) = MassVector.atom unitLabels k := by
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · exact (MassVector.affine unitLabels).start _ _
  exact (MassVector.affine unitLabels).finish _ _

theorem vector_dist {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (vector s) (vector t) = |s-t| := by
  unfold vector
  have one : unitLabels.table 0 1 = 1 := by simp [unitLabels]
  rcases le_total s t with h|h
  · rw [MassVector.blend_speed _ _ hs ht h,MassVector.dist_atom,one,mul_one,
      abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
  rw [dist_comm,MassVector.blend_speed _ _ ht hs h,MassVector.dist_atom,one,mul_one,
    abs_of_nonneg (sub_nonneg.mpr h)]

theorem vector_affine (i j : Fin 2) {s t : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (e : s = (1-t)*bit i + t*bit j) :
    vector s = MassVector.blend (MassVector.atom unitLabels i) (MassVector.atom unitLabels j) t := by
  rw [← vector_bit i,← vector_bit j]
  apply MassVector.ext
  funext k
  unfold vector
  rw [MassVector.blend_apply _ _ hs,MassVector.blend_apply _ _ ht,
    MassVector.blend_apply _ _ (interval i),MassVector.blend_apply _ _ (interval j),e]
  ring

theorem one_le_K : 1 ≤ diskK := by
  apply (le_div_iff₀ (show 0 < Real.sqrt 3 by positivity)).mpr
  rw [one_mul]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

theorem construct (M : Model n) (lab : Fin (n+1) → Fin 2)
    (lower : ∀ x y, costs unitLabels lab x y ≤ cornerDist M.pattern.faces n M.p x.val y.val) :
    ∃ φ, CoordinateMap M unitLabels lab φ := by
  obtain ⟨r,range,lip,mark⟩ := extend M lab lower
  have h : Realizes M (targets unitLabels lab) (costs unitLabels lab) diskK
      (MassVector.affine unitLabels) (fun x => vector (r x)) := by
    constructor
    · intro x y
      rw [vector_dist (range _) (range _)]
      exact (lip x y).trans (le_mul_of_one_le_left dist_nonneg one_le_K)
    · intro k hk
      rw [mark k hk]
      exact vector_bit _
    intro i j s e t ht
    exact vector_affine _ _ (range _) ht (tight_affine lip mark s e ht)
  exact ⟨_,h.coordinates⟩

end TwoLabel

end UltrametricPotentials.Moments.Flip
