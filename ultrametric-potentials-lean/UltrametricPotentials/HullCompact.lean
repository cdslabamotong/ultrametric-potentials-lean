import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import NearestUpper

/-!
# Compactness and positive representations of a finite-dimensional convex hull

Carathéodory supplies an affinely independent positive representation.
Reindex it by Fin m and bound m by the dimension plus one. For each
fixed m take the continuous image of a compact simplex times m copies
of the original set. This proves compactness for an arbitrary compact set.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip.Averaging
open Intrinsic Finset Filter Topology
open scoped Classical Pointwise

variable {ι : Type} [Fintype ι] {s : Set (ι → ℝ)} {x y : ι → ℝ}

/-- No zero coefficients and no empty tuple. The index type ι may be empty. -/
theorem positive_representation (h : x ∈ convexHull ℝ s) :
    ∃ m : ℕ, 0 < m ∧ m ≤ Fintype.card ι + 1 ∧
      ∃ (u : Fin m → ι → ℝ) (w : Fin m → ℝ), (∀ k, u k ∈ s) ∧
        (∀ k, 0 < w k) ∧ (∑ k, w k) = 1 ∧ (∑ k, w k • u k) = x := by
  obtain ⟨κ,inst,v,a,hv,ind,pos,one,rep⟩ := eq_pos_convex_span_of_mem_convexHull h
  letI := inst
  have nonempty : Nonempty κ := by
    obtain ⟨i,_,_⟩ := exists_ne_zero_of_sum_ne_zero (one.trans_ne one_ne_zero)
    exact ⟨i⟩
  have bound : Fintype.card κ ≤ Fintype.card ι + 1 := by
    have le := ind.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa only [Module.finrank_pi] using le
  let e := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ,Fintype.card_pos,bound,v ∘ e,a ∘ e,
    fun k => hv ⟨e k,rfl⟩,fun k => pos (e k),?_,?_⟩
  · exact (Equiv.sum_comp e a).trans one
  exact (Equiv.sum_comp e (fun k => a k • v k)).trans rep

def combinations (s : Set (ι → ℝ)) (m : ℕ) : Set (ι → ℝ) :=
  (fun p : (Fin m → ℝ) × (Fin m → ι → ℝ) => ∑ k, p.1 k • p.2 k) ''
    ((stdSimplex ℝ (Fin m)) ×ˢ {u | ∀ k : Fin m, u k ∈ s})

omit [Fintype ι] in
theorem combinations_compact (hs : IsCompact s) (m : ℕ) :
    IsCompact (combinations s m) := by
  have hc : IsCompact {u : Fin m → ι → ℝ | ∀ k, u k ∈ s} :=
    isCompact_pi_infinite (fun _ => hs)
  apply ((isCompact_stdSimplex (Fin m)).prod hc).image
  apply continuous_finset_sum
  intro k _
  exact ((continuous_apply k).comp continuous_fst).smul
    ((continuous_apply k).comp continuous_snd)

theorem hull_eq (s : Set (ι → ℝ)) :
    convexHull ℝ s = ⋃ m : Fin (Fintype.card ι + 2), combinations s m.val := by
  ext x
  constructor
  · intro hx
    obtain ⟨m,_,bound,u,w,hu,pos,one,hx⟩ := positive_representation hx
    exact Set.mem_iUnion.mpr ⟨⟨m,by omega⟩,(w,u),⟨⟨fun i => (pos i).le,one⟩,hu⟩,hx⟩
  intro hx
  obtain ⟨m,⟨w,u⟩,⟨hw,hu⟩,rfl⟩ := Set.mem_iUnion.mp hx
  exact (convex_convexHull ℝ s).sum_mem (t:=univ) (w:=w) (z:=u)
    (fun k _ => hw.1 k) hw.2 (fun k _ => subset_convexHull ℝ s (hu k))

theorem hull_compact (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  rw [hull_eq]
  exact isCompact_iUnion (fun m => combinations_compact hs m.val)

end UltrametricPotentials.Moments.Flip.Averaging
