import NetPlane
/-! Exact equality case for three unit-spaced terminals. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace UltrametricPotentials.Network
open Finset
open scoped Classical
variable {n m : ℕ} {b : Table n} {i j k : Fin n} {r : ℝ}

def triangle : Sites 3 := fun i =>
  if i = 0 then (0,0) else if i = 1 then (1,0) else (1/2, Real.sqrt 3 / 2)
def center : Plane := (1/2, Real.sqrt 3 / 6)

theorem side_one (i j : Fin 3) (ne : i ≠ j) : siteDist triangle i j = 1 := by
  apply (sq_eq_sq₀ (e_nonneg _ _) (by norm_num : (0:ℝ) ≤ 1)).mp
  rw [(euclidean_spec _ _).2]
  have rt := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  fin_cases i <;> fin_cases j <;> norm_num [triangle,distSq] at ne ⊢ <;> nlinarith only [rt]

theorem triangle_inj : Function.Injective triangle := by
  intro i j h
  by_contra ne
  have e := (euclidean_spec (triangle i) (triangle j)).2
  have s : euclidean (triangle i) (triangle j) = 1 := side_one i j ne
  rw [s,h] at e
  norm_num [distSq] at e

theorem spokes (i : Fin 3) : euclidean center (triangle i) = Real.sqrt 3 / 3 := by
  apply (sq_eq_sq₀ (e_nonneg _ _) (div_nonneg (Real.sqrt_nonneg _) (by norm_num))).mp
  rw [(euclidean_spec _ _).2]
  have rt := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  fin_cases i <;> norm_num [triangle,distSq,center] <;> nlinarith only [rt]

theorem mst_two : M triangle = 2 := by
  obtain ⟨b,hb⟩ := exists_bottleneck triangle
  have counts {T : Group 3} {l : ℝ} (a : Tree (siteDist triangle) T l) :
      l + 1 = (T.card : ℝ) := by
    induction a with
    | one => simp
    | @grow A l x y _ m o ih =>
      have ne : x ≠ y := fun e => o (e ▸ m)
      rw [card_insert_of_not_mem o,side_one x y ne,ih]
      push_cast
      rfl
  rw [M,plane_mst triangle_inj hb (by decide)]
  have h := counts (prim (hb.toUltra triangle_inj) (plane_greedy hb) (by simp))
  simp at h
  linarith

theorem star (p : Sites n) (x : Plane) :
    Spans (univ.image p) (univ.image fun i => (x,p i)) := by
  rintro A ⟨y,hy,ya⟩ out
  obtain ⟨z,hz,za⟩ := not_subset.mp out
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  obtain ⟨j,_,rfl⟩ := mem_image.mp hz
  by_cases h : x ∈ A
  · exact ⟨(x,p j),mem_image_of_mem _ (mem_univ j),Or.inl ⟨h,za⟩⟩
  exact ⟨(x,p i),mem_image_of_mem _ (mem_univ i),Or.inr ⟨ya,h⟩⟩

theorem steiner_le {p : Sites n} {E : Finset (Plane × Plane)}
    (sp : Spans (univ.image p) E) : S p ≤ length euclidean E := by
  unfold S steiner
  refine csInf_le ?_ ⟨E,sp,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨F,_,rfl⟩
  exact sum_nonneg fun _ _ => e_nonneg _ _

theorem sharp : M triangle = 2 ∧ S triangle = Real.sqrt 3 := by
  refine ⟨mst_two,le_antisymm ?_ ?_⟩
  · have h := steiner_le (star triangle center)
    unfold length at h
    rw [sum_image (fun i _ j _ e => triangle_inj (congrArg Prod.snd e))] at h
    simp only [spokes,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    push_cast at h
    linarith only [h]
  have h := gilbert_pollak (by decide) triangle triangle_inj
  rw [mst_two] at h
  linarith only [h]

end UltrametricPotentials.Network
