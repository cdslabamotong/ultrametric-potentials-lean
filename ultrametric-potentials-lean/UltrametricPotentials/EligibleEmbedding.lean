import EligibleCells
import ReductionPlane

/-!
# Draft 8, Section 6.4, Task E1

The graph uses Theorem 1.1's actual eligibility relation. Unordered
index pairs distinguish edges, so reversing a segment is harmless.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials
open Relation Finset
open scoped Classical

variable {n : ℕ} {p : Sites n} {b : Table n} {i j k l : Fin n}


namespace EligibleGraph

/-- Match the segment convention in the disk development. -/
theorem disk_segment (A B : Plane) : Moments.Reduce.seg A B = segment ℝ A B := by
  ext X
  rw [mem_segment_iff]
  constructor
  · rintro ⟨t,m,rfl⟩
    exact ⟨t,m,rfl⟩
  rintro ⟨t,m,rfl⟩
  exact ⟨t,m,rfl⟩

/-- Nearest-neighbour ties at a single site are all retained. -/
theorem nearest (hb : IsBottleneck p b) (ij : i ≠ j)
    (least : ∀ k, k ≠ i → distSq (p i) (p j) ≤ distSq (p i) (p k)) :
    Eligible p b i j := by
  apply (light_iff hb).mp
  refine ⟨(· = i),rfl,ij.symm,?_⟩
  rintro _ v rfl hv
  exact least v hv

theorem eligible_avoids (hp : Function.Injective p) (hb : IsBottleneck p b)
    (e : Eligible p b i j) (f : Eligible p b k l)
    (different : ({i,j} : Finset (Fin n)) ≠ {k,l}) :
    Disjoint (segment ℝ (p i) (p j)) (openSegment ℝ (p k) (p l)) :=
  (empty_diameter hp hb e).avoids ((empty_diameter hp hb f).delaunay f.1) different

theorem eligible_intersection (hp : Function.Injective p) (hb : IsBottleneck p b)
    (e : Eligible p b i j) (f : Eligible p b k l)
    (different : ({i,j} : Finset (Fin n)) ≠ {k,l}) :
    segment ℝ (p i) (p j) ∩ segment ℝ (p k) (p l) =
      p '' (({i,j} : Set (Fin n)) ∩ {k,l}) :=
  (empty_diameter hp hb e).intersection ((empty_diameter hp hb f).delaunay f.1) different

theorem eligible_disjoint (hp : Function.Injective p) (hb : IsBottleneck p b)
    (e : Eligible p b i j) (f : Eligible p b k l)
    (apart : Disjoint ({i,j} : Set (Fin n)) {k,l}) :
    Disjoint (segment ℝ (p i) (p j)) (segment ℝ (p k) (p l)) := by
  have different : ({i,j} : Finset (Fin n)) ≠ {k,l} := by
    intro eq
    have hi : i ∈ ({k,l} : Finset (Fin n)) := eq ▸ (show i ∈ ({i,j} : Finset (Fin n)) by simp)
    exact Set.disjoint_left.mp apart (Set.mem_insert i _) (by simpa using hi)
  rw [Set.disjoint_iff_inter_eq_empty,eligible_intersection hp hb e f different,
    Set.disjoint_iff_inter_eq_empty.mp apart,Set.image_empty]

/-- Connectedness is finite path reachability. The threshold clause is
stronger. Distances and radius comparisons are squared throughout. -/
structure PlaneGraph (p : Sites n) (b : Table n) : Prop where
  symmetric : Symmetric (Eligible p b)
  connected : ∀ i j, ReflTransGen (Eligible p b) i j
  level : ∀ s i j, Reach p s i j ↔ AtLevel p b s i j
  diameter : ∀ ⦃i j⦄, Eligible p b i j → ∀ k,
    4 * distSq (interpolate (p i) (p j) (1/2)) (p k) ≤ distSq (p i) (p j) ↔ k = i ∨ k = j
  no_site : ∀ ⦃i j⦄, Eligible p b i j → ∀ k, p k ∉ openSegment ℝ (p i) (p j)
  meet : ∀ ⦃i j k l⦄, Eligible p b i j → Eligible p b k l →
    ({i,j} : Finset (Fin n)) ≠ {k,l} →
    segment ℝ (p i) (p j) ∩ segment ℝ (p k) (p l) =
      p '' (({i,j} : Set (Fin n)) ∩ {k,l})

theorem task_E1 (hp : Function.Injective p) (hb : IsBottleneck p b) : PlaneGraph p b where
  symmetric := fun _ _ e => e.reverse hb
  connected := hb.eligible_connected
  level := hb.reach_iff_eligible
  diameter := fun _ _ e => (empty_diameter hp hb e).closed_iff
  no_site := fun _ _ e => (empty_diameter hp hb e).no_site hp e.1
  meet := fun _ _ _ _ e f => eligible_intersection hp hb e f

/-- Version requiring only distinct sites, with the table constructed. -/
theorem unique_plane_graph (hp : Function.Injective p) :
    ∃! b : Table n, IsBottleneck p b ∧ PlaneGraph p b := by
  obtain ⟨b,hb⟩ := exists_bottleneck p
  exact ⟨b,⟨hb,task_E1 hp hb⟩,fun _ h => h.1.unique hb⟩

end EligibleGraph
end UltrametricPotentials
