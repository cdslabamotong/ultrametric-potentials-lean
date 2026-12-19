import Theorem11Proof
import Mathlib.Tactic.FinCases

/-! Regression checks for the smallest cardinality and for a vertical
line with unequal gaps and a nonmonotone order of indices. -/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Collinear
open Delaunay EligibleGraph Hull Finset
open Moments.Flip
open scoped Classical

variable {n : ℕ} {p : Sites n} {b : Table n} {φ : Coordinates n}
  {i j k l : Fin n} {x y z : Plane} {s t r : ℝ}

theorem two_sites {p : Sites 2} (hp : Function.Injective p) :
    ∃ (b : Table 2) (φ : Coordinates 2), IsBottleneck p b ∧ IsExtension p b φ ∧
      Eligible p b 0 1 ∧ ∀ t ∈ Set.Icc (0:ℝ) 1,
        φ (interpolate (p 0) (p 1) t) = lineWeights 0 1 t := by
  obtain ⟨b,hb,φ,h⟩ := theorem11 2 (by decide) p hp
  have e : Eligible p b 0 1 := by
    apply EligibleGraph.nearest hb (by decide)
    intro k ne
    fin_cases k
    · exact (ne rfl).elim
    exact le_rfl
  exact ⟨b,φ,hb,h,e,fun t ht => funext (h.on_segment 0 1 e t ht.1 ht.2)⟩

def vertical : Sites 3 := fun i =>
  (2,if i.val = 0 then 1 else if i.val = 1 then 4 else -1)

theorem vertical_inj : Function.Injective vertical := by
  intro i j e
  have v := congrArg Prod.snd e
  fin_cases i <;> fin_cases j <;> norm_num [vertical] at v ⊢

theorem vertical_flat : ¬ Spans vertical := by
  rintro ⟨i,j,k,h⟩
  exact h (by simp [vertical,Moments.area,Tight.orient])

theorem vertical_gaps {b : Table 3} (hb : IsBottleneck vertical b) :
    Eligible vertical b 2 0 ∧ Eligible vertical b 0 1 ∧ ¬ Eligible vertical b 2 1 := by
  refine ⟨EligibleGraph.nearest hb (by decide) ?_,
    (EligibleGraph.nearest hb (i:=1) (j:=0) (by decide) ?_).reverse hb,?_⟩
  · intro k
    fin_cases k <;> norm_num [distSq,vertical]
    rfl
  · intro k
    fin_cases k <;> norm_num [distSq,vertical]
  intro e
  exact (task_E1 vertical_inj hb).no_site e 0 (mem_open_iff.mpr
    ⟨2/5,by norm_num [Set.mem_Ioo],by norm_num [vertical,interpolate]⟩)

theorem vertical_projection :
    projectHull vertical (by decide) (7,5/2) = interpolate (vertical 0) (vertical 1) (1/2) := by
  apply (project_eq_iff _ _ _ _).mpr
  refine ⟨Hull.edge_mem _ _ _ (by norm_num),fun i => ?_⟩
  simp [Intrinsic.dot,Intrinsic.rel,vertical,interpolate]
  ring_nf
  norm_num

theorem vertical_extension {b : Table 3} (hb : IsBottleneck vertical b) :
    ∃ φ, IsExtension vertical b φ ∧ φ (2,1) = vertex 0 ∧
      φ (7,5/2) = lineWeights 0 1 (1/2) ∧
      (∀ (D : Cut 3) (x y : Plane),
        |potential b φ D x - potential b φ D y| ≤ euclidean x y) := by
  have hn : 2 ≤ 3 := by decide
  have e := (vertical_gaps hb).2.1
  have ok := full_extension hn vertical_inj vertical_flat hb
  refine ⟨extend vertical b hn,ok,funext (ok.at_site 0),?_,
    simultaneous hn vertical_inj vertical_flat hb⟩
  rw [extend,Function.comp_apply,vertical_projection]
  exact affine_trace vertical_inj hb e (by norm_num)

end UltrametricPotentials.Collinear
