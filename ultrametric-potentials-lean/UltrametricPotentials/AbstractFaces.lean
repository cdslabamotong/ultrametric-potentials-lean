import VertexDisplacement

/-!
# Abstract faces before taking any metric quotient

A point is a probability vector on the corners of one face. Coordinates
on the common edge of two triangles agree by definition. Overlapping
developments do not add incidences. Only the consecutive boundary edges
are needed for connectivity, so the bounds apply more generally.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Collapse
open Finset Perturb Vary Filter Topology
open scoped Classical
variable {X : Type*} {F : Finset (Set X)} {D E : X → Plane} {a b c : X}
  {k n i j : ℕ} {s t ε : ℝ} {p q : Config}

abbrev Faces := Finset (Finset ℕ)
variable {K : Faces} {A : Finset ℕ} {x y : Node}

def simplex (A : Finset ℕ) : Set Node :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i ∈ A, x i) = 1 ∧ ∀ i ∉ A, x i = 0}

def cells (K : Faces) := K.image simplex

def domain (K : Faces) : Set Node := {x | ∃ A ∈ K, x ∈ simplex A}

abbrev Point (K : Faces) := {x : Node // x ∈ domain K}

/-- A sufficient incidence hypothesis, satisfied by any polygonal triangulation.
The closing edge and the number of vertices per cell need no separate checks. -/
structure Boundary (K : Faces) (n : ℕ) : Prop where
  size : 0 < n
  bound : ∀ A ∈ K, A ⊆ vertices n
  successive : ∀ i < n, ∃ A ∈ K, i ∈ A ∧ i+1 ∈ A

theorem corner_mem : corner i ∈ simplex A ↔ i ∈ A := by
  constructor
  · intro h
    by_contra hi
    simpa [corner] using h.2.2 i hi
  intro hi
  refine ⟨fun j => ?_,?_,?_⟩
  · unfold corner; split <;> simp
  · simp [corner,hi]
  intro j hj
  exact if_neg (show j ≠ i from fun e => hj (e.symm ▸ hi))

theorem simplex_injective : Function.Injective simplex := by
  intro A B e
  ext i
  rw [← corner_mem,← corner_mem, e]

theorem count_cells (K : Faces) : (cells K).card = K.card :=
  card_image_of_injective _ simplex_injective

theorem Boundary.weights (H : Boundary K n) : WeightsOn (cells K) id n := by
  intro W hw x hx
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hw
  exact ⟨fun i _ => hx.1 i, (sum_subset (H.bound A ha) (fun i _ hi => hx.2.2 i hi)).symm.trans hx.2.1⟩

theorem Boundary.corner_in (H : Boundary K n) (hi : i ≤ n) : corner i ∈ domain K := by
  by_cases h : i < n
  · obtain ⟨A,ha,hi,_⟩ := H.successive i h
    exact ⟨A,ha,corner_mem.mpr hi⟩
  have size := H.size
  obtain ⟨A,ha,_,hz⟩ := H.successive (i-1) (by omega)
  rw [show i-1+1=i by omega] at hz
  exact ⟨A,ha,corner_mem.mpr hz⟩

def Boundary.vertex (H : Boundary K n) (hi : i ≤ n) : Point K := ⟨corner i,H.corner_in hi⟩

theorem Boundary.to_vertex (H : Boundary K n) (hi : i ≤ n) :
    Joined (cells K) (corner 0) (corner i) := by
  induction i with
  | zero => exact .refl _ _
  | succ i ih =>
    obtain ⟨A,ha,x,y⟩ := H.successive i hi
    exact (ih (by omega)).trans (.cell (mem_image_of_mem simplex ha)
      (corner_mem.mpr x) (corner_mem.mpr y))

theorem Boundary.to_point (H : Boundary K n) (hx : x ∈ domain K) :
    Joined (cells K) (corner 0) x := by
  obtain ⟨A,ha,h⟩ := hx
  obtain ⟨i,hi,_⟩ := exists_ne_zero_of_sum_ne_zero (h.2.1.trans_ne one_ne_zero)
  exact (H.to_vertex (mem_vertices.mp (H.bound _ ha hi))).trans
    (.cell (mem_image_of_mem simplex ha) (corner_mem.mpr hi) h)

theorem Boundary.join (H : Boundary K n) (hx : x ∈ domain K) (hy : y ∈ domain K) :
    Joined (cells K) x y := (H.to_point hx).symm.trans (H.to_point hy)

/-- This is the walk formula of Draft 4, Section 5.1 on the uncollapsed domain. -/
def diskDist (K : Faces) (n : ℕ) (p : Config) (x y : Point K) :=
  intrinsic (cells K) id n p x.val y.val

theorem same_face (n : ℕ) (p : Config) (x y : Point K) (ha : A ∈ K)
    (hx : x.val ∈ simplex A) (hy : y.val ∈ simplex A) :
    diskDist K n p x y = length (position p n x.val) (position p n y.val) :=
  sameCell (position p n) (mem_image_of_mem simplex ha) hx hy

/-- Exactly the claimed coefficient 2F. Both placements are arbitrary. -/
theorem section_5_1_bound (H : Boundary K n) (p q : Config) (x y : Point K) :
    |diskDist K n p x y - diskDist K n q x y| ≤ 2*(K.card:ℝ)*maxMove n p q := by
  simpa only [diskDist,count_cells] using intrinsic_max H.weights (H.join x.property y.property) p q

theorem section_5_1_eps (H : Boundary K n) (move : ∀ i ≤ n, length (p i) (q i) ≤ ε)
    (x y : Point K) :
    |diskDist K n p x y - diskDist K n q x y| ≤ 2*(K.card:ℝ)*ε :=
  (section_5_1_bound H p q x y).trans (mul_le_mul_of_nonneg_left (maxMove_le move) (by positivity))

end UltrametricPotentials.Moments.Collapse
