import PlacementStability

/-!
# Identification with the existing Section 5.4 fan distance
No strict convexity, orientation, or nondegeneracy hypothesis is used.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Collapse
open Finset Perturb Vary Filter Topology
open scoped Classical
variable {X : Type*} {F : Finset (Set X)} {D E : X → Plane} {a b c : X}
  {k n i j : ℕ} {s t ε : ℝ} {p q : Config}
variable {K : Faces}

variable {x y : Node}
def fanFace (k : ℕ) : Finset ℕ := {0,k,k+1}
def fanFaces (n : ℕ) : Faces := (Ico 1 n).image fanFace

theorem fan_count (n : ℕ) : (fanFaces n).card = n-1 := by
  have inj : Function.Injective fanFace := by
    intro i j e
    have a : i+1 ∈ fanFace j := e ▸ (by simp [fanFace] : i+1 ∈ fanFace i)
    have b : j+1 ∈ fanFace i := e.symm ▸ (by simp [fanFace] : j+1 ∈ fanFace j)
    simp only [fanFace,mem_insert,mem_singleton] at a b
    omega
  rw [fanFaces,card_image_of_injective _ inj,Nat.card_Ico]

theorem fan_boundary (size : 2 ≤ n) : Boundary (fanFaces n) n := by
  refine ⟨by omega,?_,?_⟩
  · intro A ha l hl
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    have b := (mem_Ico.mp hk).2
    simp only [fanFace,mem_insert,mem_singleton] at hl
    rw [mem_vertices]; omega
  intro i hi
  by_cases z : i = 0
  · subst i
    exact ⟨fanFace 1,mem_image_of_mem _ (mem_Ico.mpr ⟨le_rfl,size⟩),
      by simp [fanFace],by simp [fanFace]⟩
  exact ⟨fanFace i,mem_image_of_mem _ (mem_Ico.mpr ⟨by omega,hi⟩),
    by simp [fanFace],by simp [fanFace]⟩

theorem fan_cell (hk : 0 < k) : x ∈ simplex (fanFace k) ↔ InFace k x := by
  have ne : 0 ∉ ({k,k+1} : Finset ℕ) := by simp [hk.ne]
  have nk : k ∉ ({k+1} : Finset ℕ) := by simp
  simp only [simplex,Set.mem_setOf_eq,fanFace,sum_insert ne,sum_insert nk,sum_singleton,
    InFace,add_assoc,mem_insert,mem_singleton,not_or,and_imp]

theorem fan_steps : Vary.Path (cells (fanFaces n)) (position p n) x y s ↔ Walk p n x y s := by
  constructor
  · intro w
    induction w with
    | start => exact .start
    | step _ m a b ih =>
      obtain ⟨A,ha,rfl⟩ := mem_image.mp m
      obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
      obtain ⟨pos,lt⟩ := mem_Ico.mp hk
      exact ih.step pos lt ((fan_cell pos).mp a) ((fan_cell pos).mp b)
  intro w
  induction w with
  | start => exact .start
  | step _ h l a b ih =>
    exact ih.step (mem_image_of_mem simplex (mem_image_of_mem fanFace (mem_Ico.mpr ⟨h,l⟩)))
      ((fan_cell h).mpr a) ((fan_cell h).mpr b)

theorem fan_distance_eq (n : ℕ) (p : Config) (i j : ℕ) :
    cornerDist (fanFaces n) n p i j = fanDist p n i j := by
  unfold cornerDist Vary.distances travel fanDist
  congr 1
  ext s
  exact fan_steps

theorem fan_bound (size : 2 ≤ n) (p q : Config) (hi : i ≤ n) (hj : j ≤ n) :
    |fanDist p n i j - fanDist q n i j| ≤ 2*((n-1:ℕ):ℝ)*maxMove n p q := by
  simpa only [fan_distance_eq,fan_count] using corner_bound (fan_boundary size) p q hi hj

theorem fan_continuous (size : 2 ≤ n) (hi : i ≤ n) (hj : j ≤ n) :
    Continuous (fun p => fanDist p n i j) := by
  simpa only [fan_distance_eq] using corner_continuous (fan_boundary size) hi hj

end UltrametricPotentials.Moments.Collapse
