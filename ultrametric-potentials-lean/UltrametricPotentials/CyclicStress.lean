import IntrinsicMoments

/-!
# Relabeling a single stress table at every boundary corner

All vertices are occurrences in one cyclic list. A shift is a permutation
on the finite vertex range and preserves nonconsecutive pairs, including
those whose order is reversed across the gap.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments
open Finset
variable {p : ℕ → Plane} {n a i j : ℕ} {σ : Moments.Table}

def shift (n a i : ℕ) : ℕ := if a+i ≤ n then a+i else a+i-(n+1)

theorem shift_bound (ha : a ≤ n) (hi : i ≤ n) : shift n a i ≤ n := by
  unfold shift; split <;> omega

theorem shift_sum (ha : a ≤ n) (f : ℕ → ℝ) :
    ∑ i ∈ vertices n, f (shift n a i) = ∑ i ∈ vertices n, f i := by
  refine sum_bij (fun i _ => shift n a i)
    (fun _ h => mem_vertices.mpr (shift_bound ha (mem_vertices.mp h))) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj eq
    rw [mem_vertices] at hi hj
    dsimp only [shift] at eq
    split_ifs at eq <;> omega
  · intro j hj
    rw [mem_vertices] at hj
    by_cases h : a ≤ j
    · refine ⟨j-a,mem_vertices.mpr (by omega),?_⟩
      dsimp only [shift]; split <;> omega
    · refine ⟨j+(n+1)-a,mem_vertices.mpr (by omega),?_⟩
      dsimp only [shift]; split <;> omega

def shifted (σ : Moments.Table) (n a : ℕ) (i j : ℕ) : ℝ :=
  σ (shift n a i) (shift n a j)

theorem Equilibrium.shifted (e : Equilibrium p n σ) (ha : a ≤ n) :
    Equilibrium (p ∘ shift n a) n (Moments.shifted σ n a) := by
  refine ⟨fun _ hi _ hj => e.symm _ (shift_bound ha hi) _ (shift_bound ha hj),?_,?_⟩
  · intro i hi
    exact (shift_sum ha (fun j => σ (shift n a i) j * ((p j).1-(p (shift n a i)).1))).trans
      (e.x _ (shift_bound ha hi))
  · intro i hi
    exact (shift_sum ha (fun j => σ (shift n a i) j * ((p j).2-(p (shift n a i)).2))).trans
      (e.y _ (shift_bound ha hi))

variable {X : Type*} [MetricSpace X] {C : Finset X} {v : ℕ → X}
  {F : Finset (Set X)} {D : X → Plane}

theorem DiagonalLaw.shifted (law : DiagonalLaw C v n σ) (e : Equilibrium p n σ)
    (ha : a ≤ n) : DiagonalLaw C (v ∘ shift n a) n (Moments.shifted σ n a) := by
  intro i j gap jn inner
  have hi := shift_bound ha (show i ≤ n by omega)
  have hj := shift_bound ha jn
  have cases : (shift n a i + 1 < shift n a j ∧ (0 < shift n a i ∨ shift n a j < n)) ∨
      (shift n a j + 1 < shift n a i ∧ (0 < shift n a j ∨ shift n a i < n)) := by
    unfold shift; split_ifs <;> omega
  rcases cases with ⟨lt,h⟩|⟨lt,h⟩
  · exact law _ _ lt hj h
  · have g := law _ _ lt hi h
    simp only [Function.comp_apply,Moments.shifted]
    rw [e.symm _ hi _ hj]
    exact ⟨fun ok => g.1 ok.symm,fun no => g.2 (fun ok => no ok.symm)⟩

/-- At any chosen root read the triangles in the induced boundary order.
The metric, corner occurrences, and development are fixed throughout. -/
structure CyclicDisk (D : X → Plane) (C : Finset X) (F : Finset (Set X))
    (v : ℕ → X) (n : ℕ) where
  size : 2 ≤ n
  triangulation : ∀ a, a ≤ n → Triangulation (D ∘ v ∘ shift n a) n
  indexed : ∀ a (ha : a ≤ n), Indexed D C F (v ∘ shift n a) (triangulation a ha)

theorem all_spokes (P : CyclicDisk D C F v n) (bal : Equilibrium (D ∘ v) n σ)
    (law : DiagonalLaw C v n σ) (a : ℕ) (ha : a ≤ n) (i : ℕ) (hi : 1 < i)
    (bound : i ≤ n) (spoke : (P.triangulation a ha).edge 0 i) :
    0 < height (D ∘ v ∘ shift n a) i :=
  intrinsic_moments (P.indexed a ha) (bal.shifted ha) (law.shifted bal ha) i hi bound spoke

theorem boundary_turn (P : CyclicDisk D C F v n) (bal : Equilibrium (D ∘ v) n σ)
    (law : DiagonalLaw C v n σ) (a : ℕ) (ha : a ≤ n) :
    0 < area (D (v a)) (D (v (shift n a 1))) (D (v (shift n a n))) := by
  have endpt := all_spokes P bal law a ha n P.size le_rfl (P.triangulation a ha).root
  simpa only [height,Function.comp_apply,show shift n a 0 = a by simp [shift,ha]] using endpt

end UltrametricPotentials.Moments
