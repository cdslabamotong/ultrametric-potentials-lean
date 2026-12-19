import CircleContinuity

/-!
# The two moving triangles of the fan from 0

Parameter t is the decrease of the squared length of 02. First recover
vertex 2 on base 03. Then recover vertex 1 on the moving base 02.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Perturb
open Filter Topology
variable {p : ℕ → Plane} {n : ℕ} {t : ℝ}

structure TwoFaces (p : ℕ → Plane) : Prop where
  outer : area (p 0) (p 3) (p 2) ≠ 0
  inner : area (p 0) (p 2) (p 1) ≠ 0

theorem two_faces (h : StrictPolygon p n) (size : 3 ≤ n) : TwoFaces p := by
  obtain ⟨d,f⟩ := h.fan
  constructor
  · rw [flipRight]; exact neg_ne_zero.mpr (right_ne_zero_of_mul (f.face 2 (by decide) size).ne')
  · rw [flipRight]; exact neg_ne_zero.mpr (right_ne_zero_of_mul (f.face 1 (by decide) (by omega)).ne')

def tip (p : ℕ → Plane) (t : ℝ) :=
  rebuild (p 0) (p 3) (distSq (p 0) (p 2) - t) (distSq (p 3) (p 2))
    (area (p 0) (p 3) (p 2))

def ear (p : ℕ → Plane) (t : ℝ) :=
  rebuild (p 0) (tip p t) (distSq (p 0) (p 1)) (distSq (p 2) (p 1))
    (area (p 0) (p 2) (p 1))

def move (p : ℕ → Plane) (t : ℝ) (i : ℕ) : Plane :=
  if i = 1 then ear p t else if i = 2 then tip p t else p i

theorem fixed (p : ℕ → Plane) (t : ℝ) (i : ℕ) (a : i ≠ 1) (b : i ≠ 2) :
    move p t i = p i := by simp [move,a,b]

structure Lengths (p q : ℕ → Plane) (t : ℝ) : Prop where
  diag : distSq (q 0) (q 2) = distSq (p 0) (p 2) - t
  first : distSq (q 0) (q 1) = distSq (p 0) (p 1)
  second : distSq (q 1) (q 2) = distSq (p 1) (p 2)
  third : distSq (q 2) (q 3) = distSq (p 2) (p 3)

theorem Lengths.spokes (h : Lengths p (move p t) t) (i : ℕ) (ne : i ≠ 2) :
    distSq (move p t 0) (move p t i) = distSq (p 0) (p i) := by
  by_cases one : i = 1
  · subst i; exact h.first
  rw [fixed _ _ 0 (by decide) (by decide),fixed _ _ i one ne]

theorem Lengths.sides (h : Lengths p (move p t) t) (size : 3 ≤ n) :
    FixedSides n p (move p t) := by
  intro i j lt jn adj
  rcases adj with eq|⟨rfl,rfl⟩
  · subst j
    by_cases zero : i = 0
    · subst i; exact h.first
    by_cases one : i = 1
    · subst i; exact h.second
    by_cases two : i = 2
    · subst i; exact h.third
    rw [fixed _ _ i one two,fixed _ _ (i+1) (by omega) (by omega)]
  exact h.spokes _ (by omega)

namespace TwoFaces
variable (f : TwoFaces p)
include f

theorem tip_zero : tip p 0 = p 2 := by rw [tip,sub_zero,rebuild_original f.outer]
theorem ear_zero : ear p 0 = p 1 := by rw [ear,f.tip_zero,rebuild_original f.inner]

theorem start : move p 0 = p := by
  funext i
  unfold move
  split_ifs with a b
  · subst i; exact f.ear_zero
  · subst i; exact f.tip_zero
  · rfl

theorem tip_cont (u : ℝ) : ContinuousAt (tip p) u :=
  cont_rebuild continuousAt_const continuousAt_const
    (continuousAt_const.sub continuousAt_id) continuousAt_const _ (positive_base f.outer).ne'

theorem tip_valid : ∀ᶠ u in 𝓝 (0:ℝ),
    0 < distSq (p 0) (p 3) ∧
    0 < disc (p 0) (p 3) (distSq (p 0) (p 2) - u) (distSq (p 3) (p 2)) := by
  exact stays_valid (a := fun _ => p 0) (b := fun _ => p 3)
    (r := fun u => distSq (p 0) (p 2)-u) (s := fun _ => distSq (p 3) (p 2))
    continuousAt_const continuousAt_const (continuousAt_const.sub continuousAt_id)
    continuousAt_const (sub_zero _) rfl f.outer

theorem ear_valid : ∀ᶠ u in 𝓝 (0:ℝ),
    0 < distSq (p 0) (tip p u) ∧
    0 < disc (p 0) (tip p u) (distSq (p 0) (p 1)) (distSq (p 2) (p 1)) := by
  exact stays_valid (a := fun _ => p 0) (b := tip p)
    (r := fun _ => distSq (p 0) (p 1)) (s := fun _ => distSq (p 2) (p 1))
    (x := p 1) continuousAt_const (f.tip_cont 0) continuousAt_const continuousAt_const
    rfl (by rw [f.tip_zero]) (by rw [f.tip_zero]; exact f.inner)

theorem cont_at (ht : 0 < distSq (p 0) (tip p t)) : ContinuousAt (move p) t := by
  apply continuousAt_pi.mpr
  intro i
  by_cases a : i = 1
  · subst i
    change ContinuousAt (ear p) t
    exact cont_rebuild continuousAt_const (f.tip_cont t) continuousAt_const continuousAt_const _ ht.ne'
  by_cases b : i = 2
  · subst i; exact f.tip_cont t
  simp only [fixed p _ i a b]
  exact continuousAt_const

theorem cont_zero : ContinuousAt (move p) 0 :=
  f.cont_at (by rw [f.tip_zero]; exact positive_base f.inner)

theorem local_motion : ∀ᶠ u in 𝓝 (0:ℝ), ContinuousAt (move p) u ∧ Lengths p (move p u) u := by
  apply (f.tip_valid.and f.ear_valid).mono
  intro u h
  have a := rebuild_spec (area (p 0) (p 3) (p 2)) h.1.1 h.1.2.le
  have b := rebuild_spec (area (p 0) (p 2) (p 1)) h.2.1 h.2.2.le
  refine ⟨f.cont_at h.2.1,a.1,b.1,?_,?_⟩
  · rw [distSq_comm,distSq_comm (p 1)]; exact b.2
  · rw [distSq_comm,distSq_comm (p 2)]; exact a.2

end TwoFaces
end UltrametricPotentials.Moments.Perturb
