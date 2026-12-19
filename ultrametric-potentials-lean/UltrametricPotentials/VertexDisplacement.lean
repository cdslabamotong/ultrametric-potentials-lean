import WalkStability

/-!
# The Euclidean displacement of a barycentric point
Use the weighted square inequality coordinatewise and *then* add.
This retains the Euclidean constant one, including at zero displacement.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Collapse
open Finset Perturb Vary Filter Topology
open scoped Classical
variable {X : Type*} {F : Finset (Set X)} {D E : X → Plane} {a b c : X}
  {k n i j : ℕ} {s t ε : ℝ} {p q : Config}

variable {x : Node} {B : X → Node}

def Probability (n : ℕ) (x : Node) :=
  (∀ i ≤ n, 0 ≤ x i) ∧ (∑ i ∈ vertices n, x i) = 1

theorem square_mean (w : Probability n x) (f : ℕ → ℝ) :
    (∑ i ∈ vertices n, x i*f i)^2 ≤ ∑ i ∈ vertices n, x i*(f i)^2 := by
  let μ := ∑ i ∈ vertices n, x i*f i
  calc
    _ = ∑ i ∈ vertices n, (2*μ*(x i*f i) - x i*μ^2) := by
      rw [sum_sub_distrib,← mul_sum,← sum_mul,w.2]
      unfold μ; ring
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have h := mul_nonneg (w.1 i (mem_vertices.mp hi)) (sq_nonneg (f i - μ))
      linarith only [h]

theorem displacement_sq (w : Probability n x) (p q : Config) :
    distSq (position p n x) (position q n x) ≤
      ∑ i ∈ vertices n, x i*distSq (p i) (q i) := by
  simp only [distSq,position,← sum_sub_distrib,← mul_sub,mul_add,sum_add_distrib]
  exact add_le_add (square_mean w (fun i => (p i).1 - (q i).1))
    (square_mean w (fun i => (p i).2 - (q i).2))

theorem point_displacement (w : Probability n x)
    (h : ∀ i ≤ n, length (p i) (q i) ≤ ε) :
    length (position p n x) (position q n x) ≤ ε := by
  have pos : 0 ≤ ε := (Real.sqrt_nonneg _).trans (h 0 (Nat.zero_le n))
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) pos).mp
  change length _ _ ^ 2 ≤ _
  rw [length_sq]
  apply (displacement_sq w p q).trans
  calc
    _ ≤ ∑ i ∈ vertices n, x i*ε^2 := by
      apply sum_le_sum
      intro i hi
      have le := h i (mem_vertices.mp hi)
      apply mul_le_mul_of_nonneg_left _ (w.1 i (mem_vertices.mp hi))
      rw [← length_sq]
      exact (sq_le_sq₀ (Real.sqrt_nonneg _) pos).mpr le
    _ = ε^2 := by rw [← sum_mul,w.2,one_mul]

theorem indices_nonempty (n : ℕ) : (vertices n).Nonempty :=
  ⟨0,mem_vertices.mpr (Nat.zero_le n)⟩

/-- Largest Euclidean movement among corner indices 0 through n. -/
def maxMove (n : ℕ) (p q : Config) : ℝ :=
  ((vertices n).image (fun i => length (p i) (q i))).max' ((indices_nonempty n).image _)

theorem le_maxMove (p q : Config) (hi : i ≤ n) : length (p i) (q i) ≤ maxMove n p q :=
  le_max' _ _ (mem_image_of_mem (fun j => length (p j) (q j)) (mem_vertices.mpr hi))

theorem maxMove_nonneg (n : ℕ) (p q : Config) : 0 ≤ maxMove n p q :=
  (Real.sqrt_nonneg _).trans (le_maxMove p q (Nat.zero_le n))

theorem maxMove_le (h : ∀ i ≤ n, length (p i) (q i) ≤ ε) : maxMove n p q ≤ ε := by
  apply max'_le
  intro r hr
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  exact h i (mem_vertices.mp hi)

/-- The intrinsic pseudodistance for fixed abstract cells and coordinate weights. -/
def intrinsic (F : Finset (Set X)) (B : X → Node) (n : ℕ) (p : Config) (a b : X) :=
  travel F (fun z => position p n (B z)) a b

def WeightsOn (F : Finset (Set X)) (B : X → Node) (n : ℕ) :=
  ∀ W ∈ F, ∀ z ∈ W, Probability n (B z)

theorem intrinsic_bound (weights : WeightsOn F B n) (conn : Joined F a b)
    (h : ∀ i ≤ n, length (p i) (q i) ≤ ε) :
    |intrinsic F B n p a b - intrinsic F B n q a b| ≤ 2*(F.card:ℝ)*ε :=
  travel_stability (fun W hw z hz => point_displacement (weights W hw z hz) h)
    ((Real.sqrt_nonneg _).trans (h 0 (Nat.zero_le n))) conn

theorem intrinsic_max (weights : WeightsOn F B n) (conn : Joined F a b) (p q : Config) :
    |intrinsic F B n p a b - intrinsic F B n q a b| ≤ 2*(F.card:ℝ)*maxMove n p q :=
  intrinsic_bound weights conn (fun _ hi => le_maxMove p q hi)

end UltrametricPotentials.Moments.Collapse
