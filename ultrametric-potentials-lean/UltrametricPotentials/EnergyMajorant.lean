import BarycentricMotion
import RouteMajorant
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Vary
open Intrinsic Perturb Filter Topology Finset
open scoped Classical
variable {X : Type*} [MetricSpace X] {n i j : ℕ}
  {D E U : X → Plane} {C : Finset X} {F : Finset (Set X)} {v : ℕ → X}
  {T : Triangulation (D ∘ v) n} {a b c : X} {s r : ℝ}

variable {u : Config} {q : ℝ → Config} {w : Moments.Table}

theorem original_travel (M : Indexed D C F v T) (a b : X) : travel F D a b = dist a b := by
  have cost (W) (hw : W ∈ F) (x) (hx : x ∈ W) (y) (hy : y ∈ W) :
      length (D x) (D y) = dist x y := by
    rw [length,show distSq _ _ = dist x y ^ 2 from (M.disk.cell W hw).1 x hx y hy,
      Real.sqrt_sq dist_nonneg]
  have walk : Path F D a b (dist a b) := by
    refine assembly M.disk.mesh.tree (fun a b => Path F D a b (dist a b)) ?_ ?_ a trivial b trivial
    · intro W hw x hx y hy
      rw [← cost W hw x hx y hy]
      exact oneStep D hw hx hy
    · intro x c y eq p q
      rw [eq]
      exact p.append q
  apply le_antisymm walk.bound
  simpa only [mul_zero,sub_zero] using travel_lower (E:=D) M.disk.mesh.tree (le_refl (0:ℝ))
    (fun W hw x hx y hy => by rw [cost W hw x hx y hy,add_zero]) a b

theorem Coordinates.original (B : Coordinates D v n) (M : Indexed D C F v T) :
    B.table F (D ∘ v) = corners v := by
  have same : B.warp (D ∘ v) = D := funext B.develop
  funext i j
  rw [Coordinates.table,same,original_travel M,corners]

theorem collect (B : Coordinates D v n) (w : Moments.Table) (u : Config) :
    (∑ e ∈ pairs n, w e.1 e.2 * (2*dist (v e.1) (v e.2) *
      routeRate D (B.warp u) C v n (v e.1) (v e.2))) =
    work (D ∘ v) n (tau C v n w) u := by
  unfold routeRate work tau
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro ij h
  obtain ⟨lt,le⟩ := mem_pairs.mp h
  apply sum_congr rfl
  intro e _
  simp only [pieceRate,coefficient,slope,B.vertex u (lt.le.trans le),B.vertex u le,change,
    Function.comp_apply]
  split <;> ring

/-- A touching upper bound with an explicit two-sided first variation. -/
theorem energy_major (M : Indexed D C F v T) (B : Coordinates D v n)
    (pos : PositiveWeights n w) (h : Jet q (D ∘ v) u) :
    ∃ g, Rate g (objective n w (corners v)) (work (D ∘ v) n (tau C v n w) u) ∧
      ∀ t, objective n w (B.table F (q t)) ≤ g t := by
  let Q := fun t => B.warp (q t)
  let R := fun e : ℕ × ℕ => routeRate D (B.warp u) C v n (v e.1) (v e.2)
  have each (e : ℕ × ℕ) : ∃ f, e ∈ pairs n →
      Rate f (dist (v e.1) (v e.2)) (R e) ∧
      ∀ t, Path F (Q t) (v e.1) (v e.2) (f t) := by
    by_cases he : e ∈ pairs n
    · obtain ⟨lt,le⟩ := mem_pairs.mp he
      have hi := lt.le.trans le
      have ne : v e.1 ≠ v e.2 := fun eq => lt.ne (M.distinct _ hi _ le eq)
      obtain ⟨f,hf,path⟩ := route_major (Q:=Q) M (B.jet h)
        ((M.marks _).mpr ⟨_,hi,rfl⟩) ((M.marks _).mpr ⟨_,le,rfl⟩) ne
      exact ⟨f,fun _ => ⟨hf,path⟩⟩
    exact ⟨fun _ => 0,fun m => (he m).elim⟩
  choose f hf using each
  let g := fun t => ∑ e ∈ pairs n, w e.1 e.2 * (f e t)^2
  refine ⟨g,?_,?_⟩
  · rw [← collect B w u]
    exact Rate.sum (pairs n) fun e he => (hf e he).1.square.scale (w e.1 e.2)
  intro t
  apply sum_le_sum
  intro e he
  obtain ⟨lt,le⟩ := mem_pairs.mp he
  have nonneg := travel_pos M.disk.mesh.tree (Q t) (v e.1) (v e.2)
  have le' := ((hf e he).2 t).bound
  exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ nonneg (nonneg.trans le')).mpr le')
    (pos _ _ lt le).le

end UltrametricPotentials.Moments.Vary
