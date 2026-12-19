import RealizedSelection
import CompactLimits

/-!
# Why the closed family is essential
Positive triangles alone need not be compact, even for equilateral
ultrametric lower bounds and caps coming from a positive feasible triangle.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Present
open Finset Collapse Vary Perturb Topology Filter
open scoped Classical
variable {n l i j k r : ℕ} {K L : Faces} {p q : Config} {b cap w : Moments.Table}

namespace FlatLimit

def tri : Pattern 2 := fanPattern (by decide)
def u (t : ℝ) : Config := fun i => if i = 1 then (1,0) else if i = 2 then (2,t) else 0
def lower : Moments.Table := fun i j => if i = j then 0 else 1
def caps := cornerDist tri.faces 2 (u 1)
def positive : Set (Presentation 2) :=
  {z | z ∈ family 2 lower caps ∧ StrictFaces z.1.faces z.2}

theorem ultra : UltraBounds 2 lower := by
  constructor
  · intro i _ j _
    simp [lower,eq_comm]
  intro i _ j _ k _
  unfold lower
  split_ifs <;> norm_num
  omega

theorem one_face (T : Pattern 2) : ({0,1,2} : Finset ℕ) ∈ T.faces := by
  obtain ⟨A,m,_,_⟩ := T.split.base T.size
  obtain ⟨i,j,k,_,ij,jk,le,e⟩ := T.split.face m
  rw [show i = 0 by omega,show j = 1 by omega,show k = 2 by omega] at e
  rwa [← e]

theorem triple (ij : i < j) (jk : j < k) (m : {i,j,k} ∈ tri.faces) :
    i = 0 ∧ j = 1 ∧ k = 2 := by
  have hk : k ≤ 2 := mem_vertices.mp (tri.face_bound m (by simp))
  omega

theorem height (t : ℝ) : area (u t 0) (u t 1) (u t 2) = t := by
  norm_num [area,Tight.orient,u]

theorem squared {t : ℝ} (ht : 0 ≤ t) (le : t ≤ 1) (lt : i < j) (hj : j ≤ 2) :
    1 ≤ distSq (u t i) (u t j) ∧ distSq (u t i) (u t j) ≤ distSq (u 1 i) (u 1 j) := by
  have cases : i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 2 := by omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [u,distSq] <;>
    constructor <;> nlinarith [sq_nonneg t]

theorem feasible {t : ℝ} (ht : 0 ≤ t) (le : t ≤ 1) : (tri,u t) ∈ family 2 lower caps := by
  refine ⟨⟨by simp [u],fun i hi => by simp [u,show i ≠ 1 by omega,hi.ne']⟩,?_,?_⟩
  · intro i j k ij jk m
    obtain ⟨rfl,rfl,rfl⟩ := triple ij jk m
    rwa [height]
  intro i j lt hj
  have side : IsSide 2 i j := by unfold IsSide; omega
  change lower i j ≤ cornerDist tri.faces 2 (u t) i j ∧ _
  have a := squared ht le lt hj
  rw [side_distance tri (u t) lt hj side,lower,if_neg lt.ne]
  constructor
  · apply (sq_le_sq₀ zero_le_one (Real.sqrt_nonneg _)).mp
    change (1:ℝ)^2 ≤ length (u t i) (u t j)^2
    rw [one_pow,length_sq]
    exact a.1
  intro _
  change length (u t i) (u t j) ≤ cornerDist tri.faces 2 (u 1) i j
  rw [side_distance tri (u 1) lt hj side]
  exact Real.sqrt_le_sqrt a.2

theorem strict {t : ℝ} (ht : 0 < t) (le : t ≤ 1) : (tri,u t) ∈ positive := by
  refine ⟨feasible ht.le le,?_⟩
  intro i j k ij jk m
  obtain ⟨rfl,rfl,rfl⟩ := triple ij jk m
  rwa [height]

theorem flat : (tri,u 0) ∈ family 2 lower caps ∧ (tri,u 0) ∉ positive := by
  refine ⟨feasible le_rfl zero_le_one,?_⟩
  intro h
  have v := h.2 _ _ _ (by decide : 0 < 1) (by decide : 1 < 2) (one_face tri)
  change 0 < area (u 0 0) (u 0 1) (u 0 2) at v
  rw [height] at v
  exact lt_irrefl _ v

theorem not_compact : ¬ IsCompact positive := by
  intro h
  let area2 := fun z : Presentation 2 => area (z.2 0) (z.2 1) (z.2 2)
  have cont : Continuous area2 := (area_continuous 0 1 2).comp continuous_snd
  obtain ⟨z,hz,best⟩ := h.exists_isMinOn ⟨_,strict zero_lt_one le_rfl⟩ cont.continuousOn
  have pos : 0 < area2 z :=
    hz.2 0 1 2 (by decide) (by decide) (one_face z.1)
  let t := min 1 (area2 z / 2)
  have ht : 0 < t := lt_min zero_lt_one (half_pos pos)
  have small : t < area2 z := (min_le_right _ _).trans_lt (half_lt_self pos)
  have e : area2 z ≤ area (u t 0) (u t 1) (u t 2) :=
    isMinOn_iff.mp best _ (strict ht (min_le_left _ _))
  rw [height] at e
  exact (not_le.mpr small) e

end FlatLimit

end UltrametricPotentials.Moments.Present
