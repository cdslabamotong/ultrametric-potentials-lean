import StressPairing

/-!
# Increasing slopes from supporting sides

A choice of orientation is allowed. Two signed areas give positive
scales and a strictly ordered ratio without choosing orthonormal axes.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments
variable {p : ℕ → Plane} {n i j : ℕ} {σ : Table} {d : ℝ}

def StrictPolygon (p : ℕ → Plane) (n : ℕ) : Prop :=
  2 ≤ n ∧ ∃ d : ℝ, ∀ a ≤ n, ∀ b ≤ n, (a+1 = b ∨ (a = n ∧ b = 0)) →
    ∀ c ≤ n, c ≠ a → c ≠ b → 0 < d * area (p a) (p b) (p c)

/-- Only the two supporting sides at 0 and the positive faces
of the fan at 0 are needed. -/
structure SupportingFan (p : ℕ → Plane) (n : ℕ) (d : ℝ) : Prop where
  size : 2 ≤ n
  first : ∀ i, 1 < i → i ≤ n → 0 < d * area (p 0) (p 1) (p i)
  last : ∀ i, 0 < i → i < n → 0 < d * area (p n) (p 0) (p i)
  face : ∀ i, 0 < i → i < n → 0 < d * area (p 0) (p i) (p (i+1))

theorem StrictPolygon.fan (h : StrictPolygon p n) : ∃ d, SupportingFan p n d := by
  obtain ⟨size,d,side⟩ := h
  refine ⟨d,size,?_,?_,?_⟩
  · intro i hi hn
    exact side 0 (by omega) 1 (by omega) (Or.inl rfl) i hn (by omega) (by omega)
  · intro i hi hn
    exact side n le_rfl 0 (by omega) (Or.inr ⟨rfl,rfl⟩) i hn.le (by omega) (by omega)
  · intro i hi hn
    rw [← rotate (p 0) (p i) (p (i+1))]
    exact side i hn.le (i+1) hn (Or.inl rfl) 0 (by omega) (by omega) (by omega)

def edgeHeight (p : ℕ → Plane) (d : ℝ) (a b i : ℕ) :=
  d * area (p a) (p b) (p i)

def fanScale (p : ℕ → Plane) (n : ℕ) (d : ℝ) (i : ℕ) :=
  edgeHeight p d 0 1 i + edgeHeight p d n 0 i

def fanSlope (p : ℕ → Plane) (n : ℕ) (d : ℝ) (i : ℕ) :=
  edgeHeight p d 0 1 i / fanScale p n d i

theorem edge_linear (p : ℕ → Plane) (d : ℝ) (a b : ℕ) :
    ∃ A B C : ℝ, ∀ i, edgeHeight p d a b i = A*(p i).1 + B*(p i).2 + C := by
  refine ⟨d*((p a).2-(p b).2),d*((p b).1-(p a).1),
    d*((p a).1*(p b).2-(p b).1*(p a).2),?_⟩
  intro i
  unfold edgeHeight area Tight.orient
  ring

theorem Equilibrium.edge_balanced (h : Equilibrium p n σ) (d : ℝ) (a b : ℕ) :
    Balanced n σ (edgeHeight p d a b) := by
  obtain ⟨A,B,C,e⟩ := edge_linear p d a b
  rw [funext e]
  exact h.first.linear h.second A B C

theorem Equilibrium.scale_balanced (h : Equilibrium p n σ) (d : ℝ) :
    Balanced n σ (fanScale p n d) := by
  simpa only [one_mul,add_zero,fanScale] using
    (h.edge_balanced d 0 1).linear (h.edge_balanced d n 0) 1 1 0

theorem scale_origin (p : ℕ → Plane) (n : ℕ) (d : ℝ) : fanScale p n d 0 = 0 := by
  simp [fanScale,edgeHeight]

theorem SupportingFan.positive (h : SupportingFan p n d) (i : ℕ) (hi : 0 < i) (hn : i ≤ n) :
    0 < fanScale p n d i := by
  have size := h.size
  by_cases one : i = 1
  · subst i
    simpa only [fanScale,edgeHeight,repeatRight,mul_zero,zero_add] using
      h.last 1 (by omega) (by omega)
  rcases hn.eq_or_lt with eq|lt
  · subst i
    simpa only [fanScale,edgeHeight,repeatLeft,mul_zero,add_zero] using
      h.first n (by omega) le_rfl
  exact add_pos (h.first i (by omega) hn) (h.last i hi lt)

/-- The two-by-two determinant identity for the change of coordinates. -/
theorem area_minor (a b c u v : Plane) :
    area c a u * area a b v - area a b u * area c a v =
      area a b c * area a u v := by
  unfold area Tight.orient
  ring

theorem slope_minor (p : ℕ → Plane) (n : ℕ) (d : ℝ) (i j : ℕ) :
    fanScale p n d i * edgeHeight p d 0 1 j - edgeHeight p d 0 1 i * fanScale p n d j =
      (d * area (p 0) (p 1) (p n)) * (d * area (p 0) (p i) (p j)) := by
  unfold fanScale edgeHeight
  have e := congrArg (fun x => d^2*x) (area_minor (p 0) (p 1) (p n) (p i) (p j))
  dsimp only at e
  linarith only [e]

def IncreasingFromOne (n : ℕ) (t : FieldValues) : Prop :=
  ∀ i, 0 < i → i < n → t i < t (i+1)

theorem IncreasingFromOne.lt {t : FieldValues} (h : IncreasingFromOne n t)
    (hi : 0 < i) (ij : i < j) (jn : j ≤ n) : t i < t j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases eq : i = j
    · subst i; exact h j hi jn
    exact (ih (by omega) (by omega)).trans (h j (by omega) jn)

theorem SupportingFan.increasing (h : SupportingFan p n d) :
    IncreasingFromOne n (fanSlope p n d) := by
  intro i hi hn
  apply (div_lt_div_iff₀ (h.positive i hi hn.le) (h.positive (i+1) (by omega) hn)).mpr
  have pos := mul_pos (h.first n h.size le_rfl) (h.face i hi hn)
  rw [← slope_minor] at pos
  rw [mul_comm (edgeHeight p d 0 1 (i+1))]
  exact sub_pos.mp pos

/-- A projective parametrization in two scalar equilibrium coordinates.
The identity for the transverse coordinate is needed only on the finite range. -/
structure StressFrame (n : ℕ) (σ : Table) (s t : FieldValues) : Prop where
  origin : s 0 = 0
  positive : ∀ i, 0 < i → i ≤ n → 0 < s i
  increasing : IncreasingFromOne n t
  horizontal : Balanced n σ s
  vertical : Balanced n σ (fun i => s i * t i)

theorem SupportingFan.product (h : SupportingFan p n d) (i : ℕ) (hi : i ≤ n) :
    fanScale p n d i * fanSlope p n d i = edgeHeight p d 0 1 i := by
  rcases (Nat.zero_le i).eq_or_lt with e|pos
  · subst i; simp [scale_origin,edgeHeight]
  exact mul_div_cancel₀ _ (h.positive i pos hi).ne'

theorem SupportingFan.frame (h : SupportingFan p n d) (e : Equilibrium p n σ) :
    StressFrame n σ (fanScale p n d) (fanSlope p n d) := by
  refine ⟨scale_origin _ _ _,h.positive,h.increasing,e.scale_balanced d,?_⟩
  intro i hi
  rw [← e.edge_balanced d 0 1 i hi]
  apply Finset.sum_congr rfl
  intro j hj
  dsimp only
  rw [h.product i hi,h.product j (mem_vertices.mp hj)]

end UltrametricPotentials.Moments
