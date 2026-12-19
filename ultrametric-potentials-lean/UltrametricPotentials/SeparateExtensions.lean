import ScalarInfimum
import NetSharp
import TriangleSharpness
/-! Separate choices of scalar extensions need not preserve even one affine
identity. The three functions agree with all prescribed traces and vanish
at the common outside point (-1,0). -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace UltrametricPotentials.Separate
open Finset Network
open Tight.Equilateral (unit first_unit ultra)
open scoped Classical

def single (i : Fin 3) : Cut 3 :=
  ⟨{i},singleton_nonempty _,singleton_outside (by decide) _⟩

theorem signed_value (i k : Fin 3) :
    signed unit (single i) k = vertex i k - 1/2 := by
  by_cases h : k=i
  · have m : k ∈ (single i).side := mem_singleton.mpr h
    rw [signed_in unit m,first_unit k (single i).outside (fun e => mem_compl.mp e m)]
    norm_num [vertex,h]
  · have m : k ∉ (single i).side := fun e => h (mem_singleton.mp e)
    rw [signed_out unit m,first_unit k (single i).inside m]
    norm_num [vertex,h]

theorem unit_table : siteDist triangle = unit := by
  funext i j
  by_cases h : i=j
  · subst j
    simp [siteDist,ScalarInfimum.self,unit]
  rw [side_one i j h,unit,if_neg h]

theorem bottle : IsBottleneck triangle unit := by
  obtain ⟨b,hb⟩ := exists_bottleneck triangle
  have e : unit = b := by
    funext i j
    exact le_antisymm
      (restriction ultra id (fun k l => by rw [unit_table]; exact le_rfl) hb i j)
      ((direct_le hb i j).trans_eq (congrFun (congrFun unit_table i) j))
  rwa [e]

theorem side {i j : Fin 3} (ne : i ≠ j) : Eligible triangle unit i j :=
  (eligible_iff_length bottle).mpr ⟨ne,congrFun (congrFun unit_table i) j⟩

theorem formula {φ : Coordinates 3} {x : Plane} (h : ∑ k, φ x k = 1) (i : Fin 3) :
    potential unit φ (single i) x = φ x i - 1/2 := by
  simp only [potential,signed_value,sub_mul,sum_sub_distrib,← mul_sum,h]
  simp [vertex]

theorem sum_potentials {φ : Coordinates 3} {x : Plane} (h : ∑ k, φ x k = 1) :
    ∑ i, potential unit φ (single i) x = -1/2 := by
  simp only [formula h,sum_sub_distrib,h,sum_const,card_univ,Fintype.card_fin]
  norm_num

def boundary : Set Plane :=
  {x | ∃ i j, i ≠ j ∧ ∃ t ∈ Set.Icc (0:ℝ) 1,
    x = interpolate (triangle i) (triangle j) t}

def w : Plane := (-1,0)

theorem far {x : Plane} (hx : x ∈ boundary) : 1 ≤ K * euclidean x w := by
  have fst (i : Fin 3) : 0 ≤ (triangle i).1 := by
    fin_cases i <;> norm_num [triangle]
  have xx : 0 ≤ x.1 := by
    obtain ⟨i,j,_,t,ht,rfl⟩ := hx
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (fst i)) (mul_nonneg ht.1 (fst j))
  have dist1 : 1 ≤ euclidean x w := by
    apply (sq_le_sq₀ zero_le_one (e_nonneg _ _)).mp
    rw [(euclidean_spec _ _).2]
    simp only [w,distSq]
    nlinarith only [xx,sq_nonneg x.1,sq_nonneg x.2]
  have k1 : 1 ≤ K := by
    rw [K,le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)),one_mul]
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  exact one_le_mul_of_one_le_of_one_le k1 dist1

theorem outside : w ∉ boundary := by
  intro h
  have q := far h
  norm_num [ScalarInfimum.self] at q

def datum (φ : Coordinates 3) (i : Fin 3) (x : Plane) :=
  if x=w then 0 else potential unit φ (single i) x

theorem on_boundary (φ : Coordinates 3) (i : Fin 3) {x : Plane} (hx : x ∈ boundary) :
    datum φ i x = potential unit φ (single i) x :=
  if_neg (fun e : x = w => outside (e ▸ hx))

theorem enlarged {φ : Coordinates 3} (h : IsExtension triangle unit φ) (i : Fin 3) :
    ScalarInfimum.shortOn (insert w boundary) (datum φ i) K := by
  have bound {x : Plane} (hx : x ∈ boundary) :
      |datum φ i x - datum φ i w| ≤ K * euclidean x w := by
    have cap := (single_le_sum (f := φ x) (fun j _ => h.nonneg x j)
      (mem_univ i)).trans_eq (h.sum_one x)
    rw [on_boundary _ _ hx,formula (h.sum_one x),show datum φ i w = 0 by simp [datum],sub_zero]
    exact (abs_le.mpr ⟨by linarith [h.nonneg x i],by linarith⟩ : |φ x i - 1/2| ≤ 1).trans (far hx)
  intro x hx y hy
  rcases hx with rfl|hx <;> rcases hy with rfl|hy
  · simp [ScalarInfimum.self]
  · rw [abs_sub_comm,e_symm]; exact bound hy
  · exact bound hx
  · rw [on_boundary _ _ hx,on_boundary _ _ hy]
    exact h.ordinary_cut _ _ _

def traces (F : Fin 3 → Plane → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ k,
    F k (interpolate (triangle i) (triangle j) t) =
      (1-t)*signed unit (single k) i + t*signed unit (single k) j

theorem separate_extensions :
    ∃ F : Fin 3 → Plane → ℝ, traces F ∧
      (∀ k x y, |F k x - F k y| ≤ K * euclidean x y) ∧
      (∀ x ∈ boundary, ∑ i, F i x = -1/2) ∧ (∀ i, F i w = 0) ∧
      ¬ ∃ ψ : Coordinates 3, (∀ x, ∑ k, ψ x k = 1) ∧
        ∀ i x, F i x = potential unit ψ (single i) x := by
  obtain ⟨φ,h⟩ := theorem11_fixed (by decide) triangle_inj bottle
  let F := fun k => ScalarInfimum.extend (insert w boundary) (datum φ k) K
  have agree (i : Fin 3) {x : Plane} (hx : x ∈ boundary) :
      F i x = potential unit φ (single i) x :=
    (ScalarInfimum.agrees Kpos.le (enlarged h i) (Set.mem_insert_of_mem _ hx)).trans
      (on_boundary _ _ hx)
  have zero (i) : F i w = 0 :=
    (ScalarInfimum.agrees Kpos.le (enlarged h i) (Set.mem_insert _ _)).trans (by simp [datum])
  refine ⟨F,?_,fun k => ScalarInfimum.global_bound ⟨w,Set.mem_insert _ _⟩ Kpos.le
    (enlarged h k),?_,zero,?_⟩
  · intro i j ne t ht k
    exact (agree k ⟨i,j,ne,t,ht,rfl⟩).trans (h.segment_potential _ (side ne) t ht.1 ht.2)
  · intro x hx
    exact (sum_congr rfl (fun k _ => agree k hx)).trans (sum_potentials (h.sum_one x))
  · rintro ⟨ψ,s,e⟩
    have q := sum_potentials (s w)
    simp only [← e,zero,sum_const_zero] at q
    norm_num at q

end UltrametricPotentials.Separate
