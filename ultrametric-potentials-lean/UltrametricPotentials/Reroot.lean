import BoundaryOrder
import CornerFan

/-!
# A single indexed triangulation suffices for all roots

We reorient each undirected edge by the new boundary order. An old face
on the opposite side supplies the required split whenever the edge reverses.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments

variable {n i j a : ℕ} {p : ℕ → Plane} {X : Type*} [MetricSpace X] {C : Finset X}
  {v : ℕ → X} {F : Finset (Set X)} {D : X → Plane} {T : Triangulation (D ∘ v) n}

theorem root_adjacent (S : Triangulation p n) (size : 2 ≤ n) (ha : a ≤ n) :
    adjacent S (shift n a 0) (shift n a n) := by
  by_cases eq : a = 0
  · subst a
    rw [show shift n 0 0 = 0 by simp [shift],show shift n 0 n = n by simp [shift]]
    exact Or.inl ⟨by omega,S.root⟩
  rw [show shift n a 0 = a by simp [shift,ha],
    show shift n a n = a-1 by unfold shift; split <;> omega]
  have s := side S.root (Nat.zero_le (a-1)) (by omega)
  rw [show a-1+1 = a by omega] at s
  exact Or.inr ⟨by omega,s⟩

namespace Indexed

def reroot (M : Indexed D C F v T) (size : 2 ≤ n) (a : ℕ) (ha : a ≤ n) :
    Triangulation (D ∘ v ∘ shift n a) n where
  edge l r := l < r ∧ r ≤ n ∧ adjacent T (shift n a l) (shift n a r)
  root := ⟨by omega,le_rfl,root_adjacent T size ha⟩
  split := by
    intro l r e gap
    obtain ⟨lr,rn,h⟩ := e
    have ln := lr.le.trans rn
    have mn : l+1 ≤ n := by omega
    have mid := (turn_shift ha ln mn rn).mpr (Or.inl ⟨by omega,gap⟩)
    obtain ⟨k,kn,between,L,R,f⟩ := M.forward h mid (shift_bound ha mn)
    obtain ⟨b,bn,rfl⟩ := shift_surj ha kn
    have z := (turn_shift ha ln bn rn).mp between
    unfold turn at z
    have lb : l < b := by omega
    have br : b < r := by omega
    exact ⟨b,lb,br,⟨lb,bn,L⟩,⟨br,rn,R⟩,f⟩

theorem reindexed (M : Indexed D C F v T) (size : 2 ≤ n) (a : ℕ) (ha : a ≤ n) :
    Indexed D C F (v ∘ shift n a) (M.reroot size a ha) := by
  refine ⟨M.disk,?_,?_,fun e => e.2.1,?_,?_,M.extreme,M.common⟩
  · intro x
    rw [M.marks]
    constructor
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨j,hj,e⟩ := shift_surj ha hi
      exact ⟨j,hj,congrArg v e⟩
    · rintro ⟨i,hi,e⟩
      exact ⟨_,shift_bound ha hi,e⟩
  · intro i hi j hj eq
    exact shift_inj ha hi hj (M.distinct _ (shift_bound ha hi) _ (shift_bound ha hj) eq)
  · intro l r e _
    exact M.cofacial e.2.2
  · intro l r e W hw arc j jn mem
    obtain ⟨i,li,ir,x⟩ := arc
    have rn := e.2.1
    have ln := e.1.le.trans rn
    have hin := ir.le.trans rn
    by_contra bad
    have inarc := (turn_shift ha ln hin rn).mpr (Or.inl ⟨li,ir⟩)
    have outarc := (turn_shift ha rn jn ln).mpr (by unfold turn; omega)
    exact M.noncross e.2.2 inarc outarc (shift_bound ha hin) (shift_bound ha jn) hw x mem

def cyclic (M : Indexed D C F v T) (size : 2 ≤ n) : CyclicDisk D C F v n :=
  ⟨size,M.reroot size,M.reindexed size⟩

end Indexed

/-- Strict left turns at every occurrence, from just one input triangulation. -/
theorem strict_turns (M : Indexed D C F v T) (size : 2 ≤ n)
    {σ : Moments.Table} (bal : Equilibrium (D ∘ v) n σ) (law : DiagonalLaw C v n σ) :
    ∀ a ≤ n, 0 < area (D (v a)) (D (v (shift n a 1))) (D (v (shift n a n))) :=
  boundary_turn (M.cyclic size) bal law

end UltrametricPotentials.Moments
