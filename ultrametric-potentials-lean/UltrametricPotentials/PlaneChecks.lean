import PlaneTriangulation
import EligibleChecks

/-! Regression theorems for cocircular ties and collinear hull sites. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Delaunay
open Moments EligibleGraph Finset
open scoped Classical

variable {n : ℕ} {p : Sites n} {h w : Fin n → ℝ} {i j k l : Fin n}
  {f g : Plane → ℝ} {X : Plane} {S T : Set (Fin n)}
open EligibleExamples

theorem square_spans : Spans square := by
  refine ⟨0,1,2,?_⟩
  norm_num [square,area,Tight.orient]

/-- A square requires one of its two diagonals. There is no general
position hypothesis and no choice of a preferred diagonal. -/
theorem square_diagonal {F : Finset (Set (Fin 4))} (u : Triangulates square F)
    (m : Edge F 0 1) :
    (Edge F 0 2 ∨ Edge F 1 3) ∧ ¬ (Edge F 0 2 ∧ Edge F 1 3) := by
  constructor
  · obtain ⟨k,⟨d,s⟩,_⟩ := (u.incidence m).mp
      ⟨2,by norm_num [square,area,Tight.orient]⟩
    fin_cases k
    · norm_num [square,area,Tight.orient] at d
    · norm_num [square,area,Tight.orient] at d
    · left
      exact ⟨by decide,_,s,Set.pair_subset_iff.mpr ⟨by simp,by simp⟩⟩
    right
    exact ⟨by decide,_,s,Set.pair_subset_iff.mpr ⟨by simp,by simp⟩⟩
  rintro ⟨e,f⟩
  have odd : (({0,2} : Set (Fin 4)) ∩ {1,3}) = ∅ := by
    ext l
    fin_cases l <;> simp
  obtain ⟨_,_,a,c⟩ := weak_crossing
  have meet : ((1/2,1/2) : Plane) ∈ segment ℝ (square 0) (square 2) ∩
      segment ℝ (square 1) (square 3) :=
    ⟨openSegment_subset_segment _ _ _ a,openSegment_subset_segment _ _ _ c⟩
  rw [u.edge_meet e f,odd] at meet
  simp [cell] at meet

theorem square_test {b : Table 4} (hb : IsBottleneck square b) :
    ∃ F, Triangulates square F ∧ Retains F square b ∧
      Edge F 0 1 ∧ Edge F 1 2 ∧ Edge F 2 3 ∧ Edge F 3 0 ∧
      (Edge F 0 2 ∨ Edge F 1 3) ∧ ¬ (Edge F 0 2 ∧ Edge F 1 3) := by
  obtain ⟨F,u,_,v⟩ := task_E2 square_inj square_spans
  have r := v b hb
  obtain ⟨a,c,d,e⟩ := sides hb
  exact ⟨F,u,r,r a,r c,r d,r e,square_diagonal u (r a)⟩

/-- Three sites on the base and a fourth on the diameter circle
of the first gap. The first gap must be retained despite ineligibility. -/
def splitBase : Sites 4 := fun i =>
  if i.val = 3 then (1,1) else (2 * (i.val : ℝ),0)

theorem base_inj : Function.Injective splitBase := by
  intro i j
  fin_cases i <;> fin_cases j <;> intro h <;>
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h <;> norm_num [splitBase] at h₁ h₂ ⊢

theorem base_spans : Spans splitBase := by
  refine ⟨0,2,3,?_⟩
  norm_num [splitBase,three,area,Tight.orient]

theorem base_gaps : BoundaryGap splitBase 0 1 ∧ BoundaryGap splitBase 1 2 := by
  refine ⟨⟨by decide,?_,?_⟩,⟨by decide,?_,?_⟩⟩
  · intro l
    fin_cases l <;> norm_num [splitBase,area,Tight.orient]
  · intro l h
    obtain ⟨t,⟨ht,hu⟩,eq⟩ := mem_open_iff.mp h
    have q := congrArg Prod.fst eq
    have z := congrArg Prod.snd eq
    fin_cases l <;> norm_num [splitBase,interpolate] at q z <;> linarith
  · intro l
    fin_cases l <;> norm_num [splitBase,area,Tight.orient]
  intro l h
  obtain ⟨t,⟨ht,hu⟩,eq⟩ := mem_open_iff.mp h
  have q := congrArg Prod.fst eq
  have z := congrArg Prod.snd eq
  fin_cases l <;> norm_num [splitBase,interpolate] at q z <;> linarith

theorem base_test {b : Table 4} (hb : IsBottleneck splitBase b) :
    ¬ Eligible splitBase b 0 1 ∧ ∃ F, Triangulates splitBase F ∧ Retains F splitBase b ∧
      Edge F 0 1 ∧ Edge F 1 2 ∧ ¬ Edge F 0 2 := by
  constructor
  · intro e
    have d := (empty_diameter base_inj hb e) 3 (by decide) (by decide)
    norm_num [power,splitBase,three] at d
  obtain ⟨F,u,_,v⟩ := task_E2 base_inj base_spans
  refine ⟨F,u,v b hb,u.boundary base_gaps.1,u.boundary base_gaps.2,?_⟩
  intro long
  have m : splitBase 1 ∈ segment ℝ (splitBase 0) (splitBase 2) :=
    mem_segment_iff.mpr ⟨1/2,by norm_num [Set.mem_Icc],by norm_num [splitBase,interpolate]⟩
  exact (by decide : ¬ ((1 : Fin 4) = 0 ∨ (1 : Fin 4) = 2)) ((u.edge_site long 1).mp m)

end UltrametricPotentials.Delaunay
