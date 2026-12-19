import TriangleGradient

/-!
# Euclidean geometry for arbitrary tight faces

The points of a developed face can be anywhere in the plane, with either
orientation. A positive tight edge has positive length and that length agrees
with the given ultrametric on its two labels. All distance comparisons use the
Euclidean formula of Theorem11.lean.
-/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Tight

open Finset

structure Corner (n : ℕ) where
  pt : Plane
  idx : Fin n

variable {n : ℕ} {b : Table n} {A B C : Corner n} {g : Weights n}

def Edge (b : Table n) (A B : Corner n) : Prop :=
  0 < b A.idx B.idx ∧ distSq A.pt B.pt = b A.idx B.idx ^ 2

def Face (b : Table n) (A B C : Corner n) : Prop :=
  Edge b A B ∧ Edge b A C ∧ Edge b B C

def Ordered (b : Table n) (A B C : Corner n) : Prop :=
  b A.idx B.idx ≤ b A.idx C.idx ∧ b B.idx C.idx = b A.idx C.idx

theorem edge_iff (b : Table n) (A B : Corner n) :
    Edge b A B ↔ 0 < euclidean A.pt B.pt ∧ euclidean A.pt B.pt = b A.idx B.idx := by
  obtain ⟨hn, hd⟩ := euclidean_spec A.pt B.pt
  constructor
  · rintro ⟨hp, he⟩
    have eq := (sq_eq_sq₀ hn hp.le).mp (hd.trans he)
    exact ⟨hp.trans_le eq.ge, eq⟩
  · rintro ⟨hp, he⟩
    rw [Edge, ← he]
    exact ⟨hp, hd.symm⟩

theorem Edge.symm (h : Edge b A B) (u : PositiveUltra b) : Edge b B A := by
  rw [Edge, u.symm B.idx A.idx, distSq_comm]
  exact h

theorem Face.rotate (h : Face b A B C) (u : PositiveUltra b) : Face b B C A :=
  ⟨h.2.2, h.1.symm u, h.2.1.symm u⟩

theorem ordered_of_shortest (u : PositiveUltra b)
    (h₁ : b A.idx B.idx ≤ b A.idx C.idx) (h₂ : b A.idx B.idx ≤ b B.idx C.idx) :
    Ordered b A B C := by
  exact ⟨h₁, le_antisymm
    ((u.tri B.idx A.idx C.idx).trans (max_le ((u.symm _ _).le.trans h₁) le_rfl))
    ((u.tri A.idx B.idx C.idx).trans (max_le h₂ le_rfl))⟩

/-- One of the three cyclic orders has a shortest base, including ties. -/
theorem cyclic_order (u : PositiveUltra b) (A B C : Corner n) :
    Ordered b A B C ∨ Ordered b B C A ∨ Ordered b C A B := by
  have e₁ := u.symm B.idx A.idx
  have e₂ := u.symm C.idx A.idx
  have e₃ := u.symm C.idx B.idx
  by_cases h₁ : b A.idx B.idx ≤ b A.idx C.idx
  · by_cases h₂ : b A.idx B.idx ≤ b B.idx C.idx
    · exact Or.inl (ordered_of_shortest u h₁ h₂)
    · right; left
      apply ordered_of_shortest u <;> linarith
  · by_cases h₂ : b A.idx C.idx ≤ b B.idx C.idx
    · right; right
      apply ordered_of_shortest u <;> linarith
    · right; left
      apply ordered_of_shortest u <;> linarith

/-- Barycentric parameterization with respective weights 1-s-t, s and t. -/
def place (A B C : Corner n) (s t : ℝ) : Plane :=
  ((1 - s - t) * A.pt.1 + s * B.pt.1 + t * C.pt.1,
   (1 - s - t) * A.pt.2 + s * B.pt.2 + t * C.pt.2)

def mix (A B C : Corner n) (s t : ℝ) : Weights n :=
  fun i => (1 - s - t) * vertex A.idx i + s * vertex B.idx i + t * vertex C.idx i

def inTriangle (A B C : Corner n) (x : Plane) : Prop :=
  ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧ place A B C s t = x

def orient (x y z : Plane) : ℝ :=
  (y.1 - x.1) * (z.2 - x.2) - (y.2 - x.2) * (z.1 - x.1)

theorem orient_rotate (x y z : Plane) : orient y z x = orient x y z := by
  unfold orient
  ring

theorem place_rotate (A B C : Corner n) (s t : ℝ) :
    place B C A t (1 - s - t) = place A B C s t := by
  apply Prod.ext <;> simp only [place] <;> ring

theorem mix_rotate (A B C : Corner n) (s t : ℝ) :
    mix B C A t (1 - s - t) = mix A B C s t := by
  funext i
  unfold mix
  ring

/-- The determinant certificate for positive area. -/
theorem orient_identity (x y z : Plane) :
    4 * orient x y z ^ 2 = 4 * distSq x y * distSq x z -
      (distSq x y + distSq x z - distSq y z) ^ 2 := by
  unfold distSq orient
  ring

theorem ordered_area (f : Face b A B C) (h : Ordered b A B C) :
    orient A.pt B.pt C.pt ^ 2 =
      b A.idx B.idx ^ 2 * altSq (b A.idx B.idx) (b A.idx C.idx) := by
  have e := orient_identity A.pt B.pt C.pt
  rw [f.1.2, f.2.1.2, f.2.2.2, h.2] at e
  unfold altSq
  linarith only [e]

theorem Face.nondegenerate (f : Face b A B C) (u : PositiveUltra b) :
    orient A.pt B.pt C.pt ≠ 0 := by
  have aux {X Y Z : Corner n} (a : Face b X Y Z) (h : Ordered b X Y Z) :
      orient X.pt Y.pt Z.pt ≠ 0 := by
    have hg := mul_pos (sq_pos_of_pos a.1.1) (altitude_pos a.1.1 h.1)
    rw [← ordered_area a h] at hg
    intro hz
    rw [hz] at hg
    norm_num at hg
  rcases cyclic_order u A B C with h | h | h
  · exact aux f h
  · rw [← orient_rotate A.pt B.pt C.pt]
    exact aux (f.rotate u) h
  · rw [orient_rotate C.pt A.pt B.pt]
    exact aux ((f.rotate u).rotate u) h

/-- A Euclidean distance identity in barycentric parameters. -/
theorem place_distance (A B C : Corner n) (s t p q : ℝ) :
    distSq (place A B C s t) (place A B C p q) =
      distSq A.pt B.pt * (s - p) ^ 2 + distSq A.pt C.pt * (t - q) ^ 2 +
      (distSq A.pt B.pt + distSq A.pt C.pt - distSq B.pt C.pt) * (s - p) * (t - q) := by
  simp only [distSq, place]
  ring

theorem ordered_distance (f : Face b A B C) (h : Ordered b A B C) (s t p q : ℝ) :
    distSq (place A B C s t) (place A B C p q) =
      b A.idx B.idx ^ 2 * (s - p + (t - q) / 2) ^ 2 +
      altSq (b A.idx B.idx) (b A.idx C.idx) * (t - q) ^ 2 := by
  rw [place_distance, f.1.2, f.2.1.2, f.2.2.2, h.2]
  unfold altSq
  ring

theorem pair_vertex (g : Weights n) (i : Fin n) (t : ℝ) :
    (∑ k, g k * (t * vertex i k)) = t * g i := by
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp [vertex, mul_comm]
  · intro j _ hji
    simp [vertex, hji]

theorem pair_mix (g : Weights n) (A B C : Corner n) (s t : ℝ) :
    pairing g (mix A B C s t) =
      (1 - s - t) * g A.idx + s * g B.idx + t * g C.idx := by
  simp only [pairing, mix, mul_add, sum_add_distrib]
  rw [pair_vertex, pair_vertex, pair_vertex]

/-- A scalar increment in the two orthogonal directions of the face. -/
theorem pair_increment (g : Weights n) (A B C : Corner n) (s t p q : ℝ) :
    pairing g (mix A B C s t) - pairing g (mix A B C p q) =
      (g B.idx - g A.idx) * (s - p + (t - q) / 2) +
      (g C.idx - (g A.idx + g B.idx) / 2) * (t - q) := by
  rw [pair_mix, pair_mix]
  ring

def ParametricBound (A B C : Corner n) (g : Weights n) : Prop :=
  ∀ s t p q : ℝ,
    3 * (pairing g (mix A B C s t) - pairing g (mix A B C p q)) ^ 2 ≤
    4 * distSq (place A B C s t) (place A B C p q)

theorem ordered_bound (f : Face b A B C) (h : Ordered b A B C)
    (u : PositiveUltra b) (hg : Compatible b g) : ParametricBound A B C g := by
  intro s t p q
  rw [pair_increment, ordered_distance f h]
  exact displacement_bound (sq_pos_of_pos f.1.1) (altitude_pos f.1.1 h.1)
    (compatible_certificate u hg f.1.1 h.1 h.2) _ _

theorem ParametricBound.unrotate (h : ParametricBound B C A g) : ParametricBound A B C g := by
  intro s t p q
  have a := h t (1 - s - t) q (1 - p - q)
  rw [place_rotate, place_rotate, mix_rotate, mix_rotate] at a
  exact a

/-- The bound holds in the input ordering, including all possible base ties. -/
theorem Face.parametric_bound (f : Face b A B C) (u : PositiveUltra b)
    (hg : Compatible b g) : ParametricBound A B C g := by
  rcases cyclic_order u A B C with h | h | h
  · exact ordered_bound f h u hg
  · exact (ordered_bound (f.rotate u) h u hg).unrotate
  · exact (ordered_bound ((f.rotate u).rotate u) h u hg).unrotate.unrotate

end UltrametricPotentials.Tight
