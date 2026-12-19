import DiskCoordinates

/-!
# Draft 7, Section 6.1. Testing convergence by signed cuts

The metric is the one already used for gluing. There are finitely many cuts,
so a single eventual estimate works for whichever cut attains the maximum.
The index of a convergent family can be an arbitrary filter.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Finset Filter Topology

variable {q : ℕ} {D : LabelMetric q}

namespace MassVector

theorem cut_distance_le (c : Cut q) (x y : MassVector D) :
    dist (cutValue D c x.weights) (cutValue D c y.weights) ≤ dist x y := by
  rw [Real.dist_eq, cut_diff, distance]
  exact le_cutNorm D.size D.table _ c

theorem attaining_cut (x y : MassVector D) :
    ∃ c : Cut q, dist (cutValue D c x.weights) (cutValue D c y.weights) = dist x y := by
  obtain ⟨c, e⟩ := (cutNorm_max D.size D.table (x.weights - y.weights)).1
  refine ⟨c, ?_⟩
  rw [Real.dist_eq, cut_diff, distance]
  exact e

theorem continuous_cut (D : LabelMetric q) (c : Cut q) :
    Continuous (fun x : MassVector D => cutValue D c x.weights) := by
  rw [Metric.continuous_iff]
  exact fun x ε hε => ⟨ε, hε, fun y hy => (cut_distance_le c y x).trans_lt hy⟩

variable {ι : Type*} {l : Filter ι} {u : ι → MassVector D} {x : MassVector D}

theorem tendsto_iff_cuts :
    Tendsto u l (𝓝 x) ↔
      ∀ c : Cut q, Tendsto (fun a => cutValue D c (u a).weights) l
        (𝓝 (cutValue D c x.weights)) := by
  constructor
  · exact fun h c => ((continuous_cut D c).tendsto x).comp h
  intro h
  letI : Finite (Cut q) := Finite.of_injective (Cut.side (n := q)) (by
    rintro ⟨A, _, _⟩ ⟨B, _, _⟩ e
    change A = B at e
    subst B
    rfl)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have allCuts : ∀ᶠ a in l, ∀ c : Cut q,
      dist (cutValue D c (u a).weights) (cutValue D c x.weights) < ε :=
    eventually_all.mpr fun c => Metric.tendsto_nhds.mp (h c) ε hε
  apply allCuts.mono
  intro a ha
  obtain ⟨c, e⟩ := attaining_cut (u a) x
  exact e ▸ ha c

theorem tendsto_of_coordinates
    (h : ∀ k, Tendsto (fun a => (u a).weights k) l (𝓝 (x.weights k))) :
    Tendsto u l (𝓝 x) := by
  apply tendsto_iff_cuts.mpr
  intro c
  unfold cutValue
  exact tendsto_finset_sum univ (fun k _ => tendsto_const_nhds.mul (h k))

theorem continuous_of_coordinates {X : Type*} [TopologicalSpace X] {f : X → MassVector D}
    (h : ∀ k, Continuous (fun a => (f a).weights k)) : Continuous f := by
  exact continuous_iff_continuousAt.mpr fun a =>
    tendsto_of_coordinates (fun k => (h k).tendsto a)

end MassVector
end UltrametricPotentials.Moments.Flip
