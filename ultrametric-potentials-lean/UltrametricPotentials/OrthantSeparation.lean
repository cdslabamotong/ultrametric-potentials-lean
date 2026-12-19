import HullCompact

/-!
# Direct separation by a nonnegative vector

The nearest point y in the convex hull plus the nonnegative orthant
lies above x. For x outside the set, a = y - x separates strictly,
with gap equal to the sum of the squared coordinate displacements.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip.Averaging
open Intrinsic Finset Filter Topology
open scoped Classical Pointwise

variable {ι : Type} [Fintype ι] {s : Set (ι → ℝ)} {x y : ι → ℝ}

omit [Fintype ι] in
theorem upper_convex (hs : Convex ℝ s) : Convex ℝ (upper s) := by
  intro v hv w hw a b ha hb e
  obtain ⟨v',v's,vl⟩ := mem_upper.mp hv
  obtain ⟨w',w's,wl⟩ := mem_upper.mp hw
  refine mem_upper.mpr ⟨a • v' + b • w',hs v's w's ha hb e,?_⟩
  intro i
  exact add_le_add (mul_le_mul_of_nonneg_left (vl i) ha) (mul_le_mul_of_nonneg_left (wl i) hb)

/-- The whole closed convex set is on the far side of the separating
hyperplane. Its nearest point realizes the given lower bound. -/
theorem strict_separator (hs : IsCompact s) (ne : s.Nonempty)
    (outside : x ∉ upper (convexHull ℝ s)) :
    ∃ (a y : ι → ℝ), (∀ i, 0 ≤ a i) ∧ y ∈ upper (convexHull ℝ s) ∧
      dotProduct a x < dotProduct a y ∧
      ∀ z ∈ upper (convexHull ℝ s), dotProduct a y ≤ dotProduct a z := by
  obtain ⟨y,hy,le,best⟩ := nearest_upper (hull_compact hs)
    (ne.mono (subset_convexHull ℝ s)) x
  have hxy : x ≠ y := by rintro rfl; exact outside hy
  refine ⟨y-x,y,fun i => sub_nonneg.mpr (le i),hy,?_,?_⟩
  · exact sub_pos.mp ((gap_positive hxy).trans_eq (gap_dot x y))
  intro z hz
  apply nearest_halfspace best
  intro t ht
  exact (upper_convex (convex_convexHull ℝ s)) hy hz
    (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel _ _)

/-- The support test needs no separate nonemptiness assumption. -/
theorem support_implies_membership (hs : IsCompact s)
    (h : ∀ a : ι → ℝ, (∀ i, 0 ≤ a i) → ∃ v ∈ s, dotProduct a v ≤ dotProduct a x) :
    x ∈ upper (convexHull ℝ s) := by
  obtain ⟨v,hv,_⟩ := h 0 (fun _ => le_rfl)
  by_contra out
  obtain ⟨a,y,nn,_,lt,sep⟩ := strict_separator hs ⟨v,hv⟩ out
  obtain ⟨b,hb,le⟩ := h a nn
  have mem : b ∈ upper (convexHull ℝ s) :=
    mem_upper.mpr ⟨b,subset_convexHull ℝ s hb,le_rfl⟩
  exact (not_lt_of_ge ((sep b mem).trans le)) lt

/-- Finite-dimensional simultaneous domination. -/
theorem simultaneous (hs : IsCompact s)
    (h : ∀ a : ι → ℝ, (∀ i, 0 ≤ a i) → ∃ v ∈ s, dotProduct a v ≤ dotProduct a x) :
    ∃ m : ℕ, 0 < m ∧ m ≤ Fintype.card ι + 1 ∧
      ∃ (u : Fin m → ι → ℝ) (w : Fin m → ℝ), (∀ k, u k ∈ s) ∧
        (∀ k, 0 < w k) ∧ (∑ k, w k) = 1 ∧ ∀ i, ∑ k, w k * u k i ≤ x i := by
  obtain ⟨v,hv,le⟩ := mem_upper.mp (support_implies_membership hs h)
  obtain ⟨m,pos,bound,u,w,hu,hw,one,eq⟩ := positive_representation hv
  refine ⟨m,pos,bound,u,w,hu,hw,one,fun i => ?_⟩
  rw [← eq] at le
  simpa only [sum_apply,Pi.smul_apply,smul_eq_mul] using le i

end UltrametricPotentials.Moments.Flip.Averaging
