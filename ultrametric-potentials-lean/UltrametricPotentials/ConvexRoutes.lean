import StraightDiagonals

/-!
# Distances between corners after the moment argument

For each interval in the triangulation, connect each endpoint to
each intermediate corner. The one missing connection after a split
is the second diagonal in a convex quadrilateral.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments
open Intrinsic Set
variable {n i j : ℕ} {X : Type*} [MetricSpace X] {C : Finset X}
  {v : ℕ → X} {F : Finset (Set X)} {D : X → Plane} {T : Triangulation (D ∘ v) n}
  {σ : Table}

namespace Indexed
variable (M : Indexed D C F v T)
include M

theorem interval_straight (stars : OrderedStars T) {l r : ℕ} (base : T.edge l r)
    (li : l < i) (ir : i < r) : Straight D (v l) (v i) ∧ Straight D (v i) (v r) := by
  let G := (M.disk.mesh.tree.piece M.disk.cell).toCAT
  have dev := M.disk.mesh.charts.development G
  obtain ⟨k,lk,kr,L,R,face⟩ := T.split base (by omega)
  have lr := (M.edge_clear base (li.trans ir)).straight dev
  have left := (M.edge_clear L lk).straight dev
  have right := (M.edge_clear R kr).straight dev
  have rn := M.bound base
  have outer : adjacent T l r := Or.inl ⟨by omega,base⟩
  rcases lt_trichotomy i k with lt|eq|gt
  · obtain ⟨a,b⟩ := interval_straight stars L li lt
    have s := stars.interval L li lt (M.bound L)
    have x := s.right r rn (Or.inr kr) (Or.inl ⟨kr,R⟩)
    have y := s.left r rn (Or.inr kr) outer
    exact ⟨a,diagonal_straight G dev b right lr.symm a.symm left.symm
      (quad_meet (cycle_pos (cycle_pos x)) (cycle_pos y) (cycle_pos s.base) (cycle_pos face))⟩
  · subst i; exact ⟨left,right⟩
  · obtain ⟨a,b⟩ := interval_straight stars R gt ir
    have s := stars.interval R gt ir rn
    have x := s.left l (by omega) (Or.inl lk) (Or.inr ⟨lk,L⟩)
    have y := s.right l (by omega) (Or.inl lk) outer.symm
    exact ⟨diagonal_straight G dev left a b lr right
      (quad_meet (cycle_pos (cycle_pos x)) (cycle_pos y) face s.base),b⟩
termination_by r-l
decreasing_by all_goals omega

theorem corners_straight (size : 2 ≤ n) (e : Equilibrium (D ∘ v) n σ)
    (law : DiagonalLaw C v n σ) (hi : i ≤ n) (hj : j ≤ n) (ne : i ≠ j) :
    Straight D (v i) (v j) := by
  have root : shift n i 0 = i := by simp [shift,hi]
  obtain ⟨k,hk,eq⟩ := shift_surj hi hj
  have pos : 0 < k := by
    by_contra! h
    have z : k = 0 := by omega
    rw [z,root] at eq
    exact ne eq
  have m := M.reindexed size i hi
  have stars := m.ordered_stars size (e.shifted hi) (law.shifted e hi)
  have edge := (M.reroot size i hi).root
  have h : Straight D ((v ∘ shift n i) 0) ((v ∘ shift n i) k) := by
    rcases hk.eq_or_lt with last|inside
    · subst k
      let G := (M.disk.mesh.tree.piece M.disk.cell).toCAT
      exact (m.edge_clear edge (by omega)).straight (M.disk.mesh.charts.development G)
    exact (m.interval_straight stars edge pos inside).1
  simpa only [Function.comp_apply,root,eq] using h

theorem corners_clear (size : 2 ≤ n) (e : Equilibrium (D ∘ v) n σ)
    (law : DiagonalLaw C v n σ) (hi : i ≤ n) (hj : j ≤ n) (ne : i ≠ j) :
    Clear C (v i) (v j) := by
  intro z hz between
  obtain ⟨k,hk,rfl⟩ := (M.marks z).mp hz
  have ki : i ≠ k := fun eq => between.1 (congrArg v eq.symm)
  have kj : j ≠ k := fun eq => between.2.1 (congrArg v eq.symm)
  obtain ⟨_,d,sides⟩ := M.strict_polygon size e law
  let b := if k < n then k+1 else 0
  have bn : b ≤ n := by unfold b; split <;> omega
  have adj : k+1 = b ∨ k = n ∧ b = 0 := by unfold b; split <;> omega
  let A := fun a => d * area (D (v k)) (D (v b)) (D (v a))
  have pos := sides k hk b bn adj
  have weak (a : ℕ) (ha : a ≤ n) (ak : a ≠ k) : 0 ≤ A a := by
    by_cases eq : a = b
    · subst a; simp [A]
    exact (pos a ha ak eq).le
  have one : 0 < A i ∨ 0 < A j := by
    by_cases eq : i = b
    · exact Or.inr (pos j hj kj (by omega))
    exact Or.inl (pos i hi ki eq)
  let G := (M.disk.mesh.tree.piece M.disk.cell).toCAT
  have dev := M.disk.mesh.charts.development G
  obtain ⟨t,ht,eq⟩ := between.param G
  have lin : D (v k) = point (D (v i)) (D (v j)) t := by
    rw [← eq]
    exact developed_segment dev G (M.corners_straight size e law hi hj ne) ⟨ht.1.le,ht.2.le⟩
  have zero : d * area (D (v k)) (D (v b)) (point (D (v i)) (D (v j)) t) = 0 := by
    rw [← lin,repeatLeft,mul_zero]
  have sign := blend_strict ht (weak i hi ki) (weak j hj kj) one
  rw [along] at zero
  unfold A at sign
  linarith only [sign,zero]

end Indexed
end UltrametricPotentials.Moments
