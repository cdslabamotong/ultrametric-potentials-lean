import FlipDisk
/-! A downward bend on the material chord certifies a diagonal flip.
All three samples use the same affine parameter on IJ. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Reduce
open scoped Classical
variable {a b c d i j x y z : Plane} {s t u : ℝ} {w : Plane → ℝ}


structure Downward (i j a b c d : Plane) (s t u : ℝ) : Prop where
  st : s < t
  tu : t < u
  line : area b a (point i j t) = 0
  after : 0 < area b a (point i j u)
  drop : slope (interp (height i j) a d b) i j t u <
    slope (interp (height i j) a b c) i j s t

theorem Downward.strict (h : Downward i j a b c d s t u) (p : PairPos a b c d) :
    0 < defect (height i j) a b c d :=
  (bend_iff p _ h.st h.tu h.line h.after).mp h.drop

/-- The first maximum works even if a constant interval begins there. -/
theorem first_peak (h : PairPos a b c d) (st : s < t) (tu : t < u)
    (onLine : area b a (point i j t) = 0) (after : 0 < area b a (point i j u))
    (inc : interp (height i j) a b c (point i j s) < interp (height i j) a b c (point i j t))
    (dec : interp (height i j) a d b (point i j u) ≤ interp (height i j) a b c (point i j t)) :
    Downward i j a b c d s t u := by
  rw [seam_equal h _ onLine] at dec
  exact ⟨st,tu,onLine,after,lt_of_le_of_lt
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr dec) (sub_nonneg.mpr tu.le))
    (div_pos (sub_pos.mpr inc) (sub_pos.mpr st))⟩

theorem interp_mix (h : 0 < area a b c) (w : Plane → ℝ) (s t : ℝ) :
    interp w a b c (mix3 a b c s t) = (1-s-t)*w a + s*w b + t*w c := by
  unfold interp
  apply (div_eq_iff h.ne').mpr
  simp only [mix3,area,Tight.orient]
  ring

/-- The actual local drop uses ordinary unsigned area. -/
theorem exact_drop (h : ConvexQuad a b c d) (w : Plane → ℝ) :
    pairCost w a b c d - pairCost w d c a b =
      (|area a b c| / 2) * (interp w a b c d - w d) := by
  rw [cost_identity h,defect_extrapolate h.abc,abs_of_pos h.abc]
  ring

theorem task_A (pos : PairPos a b c d) (bend : Downward i j a b c d s t u) :
    ConvexQuad a b c d ∧ Meet a b d c ∧ patch a b c d = patch d c a b ∧
    pairCost (height i j) a b c d - pairCost (height i j) d c a b =
      (|area a b c| / 2) * (interp (height i j) a b c d - height i j d) ∧
    pairCost (height i j) d c a b < pairCost (height i j) a b c d := by
  have g := bend.strict pos
  have h := convex_of_defect pos g
  exact ⟨h,h.meet,h.same_patch,exact_drop h _,drop_of_defect pos g⟩

theorem task_A_realized {n a b c d : ℕ} (M : Realize.Model n)
    (m : ({a,b,c} : Finset ℕ) ∈ M.pattern.faces)
    (k : ({a,d,b} : Finset ℕ) ∈ M.pattern.faces)
    (pos : PairPos (M.p a) (M.p b) (M.p c) (M.p d))
    (bend : Downward i j (M.p a) (M.p b) (M.p c) (M.p d) s t u) :
    ConvexQuad (M.p a) (M.p b) (M.p c) (M.p d) ∧
    pairCost (height i j) (M.p d) (M.p c) (M.p a) (M.p b) <
      pairCost (height i j) (M.p a) (M.p b) (M.p c) (M.p d) ∧
    ∀ x y : M.Space, travel (newCells M a b c d) M.dev x y = dist x y := by
  have g := bend.strict pos
  have h := convex_of_defect pos g
  exact ⟨h,drop_of_defect pos g,realized_metric M m k h⟩

/-- Assemble the full disk move, allowing arbitrary unchanged arms and
arbitrary outside trace tests. -/
theorem task_A_disk {α : Type} {p : α → Plane} {a b c d : α} {L R B C : Arm α}
    (pos : Positive p (focus a b c (.fork L d R) B C))
    (bend : Downward i j (p a) (p b) (p c) (p d) s t u) :
    let old := focus a b c (.fork L d R) B C
    let new := focus d c a (.fork R b B) C L
    Positive p new ∧ new.size = old.size ∧ List.IsRotated old.rim new.rim ∧
      phi (height i j) p new < phi (height i j) p old ∧
      ∀ (Y : Type*) [MetricSpace Y] (k : ℝ) (Q : Rule α Y),
        Solves p k Q old ↔ Solves p k Q new := by
  have g := bend.strict (pair_positive pos)
  have h := convex_of_defect (pair_positive pos) g
  refine ⟨flip_positive h pos,flip_size,flip_rim _ _ _ _ _ _ _ _,?_,?_⟩
  · apply sub_pos.mp
    rw [phi_difference h]
    exact half_pos g
  intro Y inst k Q
  exact flip_traces h

end UltrametricPotentials.Moments.Flip
