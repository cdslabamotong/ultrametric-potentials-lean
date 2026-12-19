import HullTransfer
import TreeChecks

/-! Concrete checks on opposite kinds of shared side. The interior
spoke test proves the two contacting triangles are in distinct
components. The square test checks an actual retained diagonal. -/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Hull
open Delaunay Dual Assembly Finset
open scoped Classical
open Moments.Reduce Moments.Flip Moments.Collapse Moments.Present
open Moments.Perturb Moments.Vary
variable {n : ℕ} {p : Sites n} {b : Table n} {F : Finset (Set (Fin n))}
  {A B C : Face F} {i j k : Fin n} {U : Finset (Face F)}
  {s t : ℕ} {r : ℝ} {x y z : Plane} {I J : Finset ℕ} {v w : Node}

open EligibleExamples

theorem square_glued :
    ∃ (b : Table 4) (F : Finset (Set (Fin 4))), IsBottleneck square b ∧
      Triangulates square F ∧ Retains F square b ∧
      ∃ (a : Family square b F) (φ : Coordinates 4), Glues a φ ∧ OnHull square b φ ∧
      ∃ (A B : Face F) (i j : Fin 4), Across square b A i j B ∧
        A ≠ B ∧ part square b A = part square b B ∧
        ∀ x ∈ segment ℝ (square i) (square j),
          a.face A x = φ x ∧ a.face B x = φ x := by
  obtain ⟨b,hb⟩ := exists_bottleneck square
  obtain ⟨F,u,keep,_,A,B,v,_⟩ := square_bridge hb
  obtain ⟨a,φ,g,h,_⟩ := task_E5 square_inj hb u keep
  obtain ⟨i,j,e⟩ := v
  have d : Across square b A i j B := e
  refine ⟨b,F,hb,u,keep,a,φ,g,h,A,B,i,j,d,d.adj.ne,
    SimpleGraph.ConnectedComponent.eq.mpr d.adj.reachable,?_⟩
  intro x m
  rw [← cell_pair,← common_pair d.1 d.2.1] at m
  exact ⟨(g.face A (cell_mono square Set.inter_subset_left m)).symm,
    (g.face B (cell_mono square Set.inter_subset_right m)).symm⟩

theorem isolated_hub_face {b : Table 4} {F : Finset (Set (Fin 4))}
    (hb : IsBottleneck hub b) (u : Triangulates hub F)
    {A : Face F} (eq : A.val = {0,1,2}) (B : Face F) : ¬ (retained hub b F).Adj A B := by
  rintro ⟨i,j,v,w,no,_⟩
  have face : LeftFace hub F 0 1 2 :=
    ⟨by norm_num [hub,Moments.area,Tight.orient],by rw [← eq]; exact A.property⟩
  obtain ⟨s,t,_⟩ := spokes hb
  rcases (turn_iff u v face).mpr eq.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact no s
  · obtain ⟨k,_,pos⟩ := w
    fin_cases k <;> norm_num [hub,three,Moments.area,Tight.orient] at pos
  exact no (t.reverse hb)

/-- Two different disks contact along the spoke from 0 to 2. The
entire closed spoke, with both endpoints, has one prescribed value. -/
theorem spoke_glued :
    ∃ (b : Table 4) (F : Finset (Set (Fin 4))), IsBottleneck hub b ∧
      Triangulates hub F ∧ Retains F hub b ∧ Eligible hub b 0 2 ∧
      ∃ (A B : Face F), OnLeft hub A.val 2 0 ∧ OnLeft hub B.val 0 2 ∧
        part hub b A ≠ part hub b B ∧ Nonempty (Family hub b F) ∧
        ∀ (a : Family hub b F) (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 →
          a.face A (interpolate (hub 2) (hub 0) (1-t)) = lineWeights 0 2 t ∧
          a.face B (interpolate (hub 0) (hub 2) t) = lineWeights 0 2 t ∧
          a.paste (interpolate (hub 0) (hub 2) t) = lineWeights 0 2 t := by
  obtain ⟨b,F,hb,_,u,_,keep⟩ := plane_data hub_inj hub_spans
  obtain ⟨m,d,_⟩ := hub_faces hb u keep
  let A : Face F := ⟨_,m⟩
  let B : Face F := ⟨_,d⟩
  have v : OnLeft hub A.val 2 0 :=
    ⟨1,by change ({0,1,2} : Set (Fin 4)) = _; rw [Set.insert_comm 2 0,Set.pair_comm 2 1],
       by norm_num [hub,Moments.area,Tight.orient]⟩
  have w : OnLeft hub B.val 0 2 :=
    ⟨3,rfl,by norm_num [hub,three,Moments.area,Tight.orient]⟩
  have ne : part hub b A ≠ part hub b B := by
    intro eq
    have reach : (retained hub b F).Reachable A B := SimpleGraph.ConnectedComponent.eq.mp eq
    rcases ((SimpleGraph.reachable_iff_reflTransGen _ _).mp reach).cases_head with h|⟨Z,h,_⟩
    · exact v.opposite w (congrArg Subtype.val h)
    exact isolated_hub_face hb u (A:=A) rfl Z h
  have e := (spokes hb).2.1
  refine ⟨b,F,hb,u,keep,e,A,B,v,w,ne,family_exists hub_inj hb u keep,?_⟩
  intro a t ht
  rw [reverse_parameter]
  exact ⟨a.trace hb u v.ends.2.1 v.ends.1 e ht,a.trace hb u w.ends.1 w.ends.2.1 e ht,
    (a.glues hb u).trace hb u keep e ht⟩

end UltrametricPotentials.Hull
