import StressCertificate

/-!
# Draft 3, Lemma 5.2. Sign of the stress form

No boundary sign or strict diagonal sign is required. A separate
equality criterion uses just the weight of the chord across vertex 0.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments
variable {p : ℕ → Plane} {n : ℕ} {σ : Table} {d : ℝ} {z : FieldValues}

theorem SupportingFan.stress_nonpos (h : SupportingFan p n d) (e : Equilibrium p n σ)
    (diag : NonnegDiagonals n σ) (z : FieldValues) : stressForm n σ z ≤ 0 :=
  (h.frame e).nonpositive e.symm diag z

/-- The sum is over each unordered pair once. In particular it includes
both incident sides of the distinguished vertex. -/
theorem lemma_5_2 (polygon : StrictPolygon p n) (e : Equilibrium p n σ)
    (diag : NonnegDiagonals n σ) (z : ℕ → ℝ) :
    (∑ ij ∈ pairs n, σ ij.1 ij.2 * (z ij.1 - z ij.2)^2) ≤ 0 := by
  obtain ⟨_,h⟩ := polygon.fan
  exact h.stress_nonpos e diag z

def AffineOnVertices (p : ℕ → Plane) (n : ℕ) (z : FieldValues) : Prop :=
  ∃ A B C : ℝ, ∀ i ≤ n, z i = A * (p i).1 + B * (p i).2 + C

theorem AffineOnVertices.zero (aff : AffineOnVertices p n z) (e : Equilibrium p n σ) :
    stressForm n σ z = 0 := by
  obtain ⟨A,B,C,h⟩ := aff
  have bal : Balanced n σ z := by
    intro i hi
    have k := e.first.linear e.second A B C i hi
    rw [← k]
    apply Finset.sum_congr rfl
    intro j hj
    rw [h i hi,h j (mem_vertices.mp hj)]
  exact bal.form_zero e.symm

theorem SupportingFan.affine_of_zero (h : SupportingFan p n d) (e : Equilibrium p n σ)
    (diag : NonnegDiagonals n σ) (across : n = 2 ∨ 0 < σ 1 n)
    (zero : stressForm n σ z = 0) : AffineOnVertices p n z := by
  let s := fanScale p n d
  let t := fanSlope p n d
  have f : StressFrame n σ s t := h.frame e
  have size := h.size
  have exactEnd : defect t (normalized s z) 1 n = 0 := by
    rcases across with small|pos
    · have step := f.increasing 1 (by decide) size
      have k := defect_next step (normalized s z)
      rw [show 1+1 = n by omega] at k
      exact k
    · exact f.zero_defect e.symm diag zero (by decide) size le_rfl pos
  obtain ⟨a,b,law⟩ := f.increasing.affine_of_zero (by decide) size le_rfl exactEnd
  have lin (i : ℕ) (hi : i ≤ n) :
      z i = a*fanScale p n d i + b*edgeHeight p d 0 1 i + z 0 := by
    rcases (Nat.zero_le i).eq_or_lt with eq|pos
    · subst i; simp [scale_origin,edgeHeight]
    have eq := f.recover z i hi
    rw [law i pos hi,mul_add,mul_comm b,← mul_assoc] at eq
    have prod : s i * t i = edgeHeight p d 0 1 i := h.product _ hi
    rw [prod] at eq
    unfold s at eq
    linarith only [eq]
  obtain ⟨A,B,C,L⟩ := edge_linear p d 0 1
  obtain ⟨U,V,W,R⟩ := edge_linear p d n 0
  refine ⟨a*(A+U)+b*A,a*(B+V)+b*B,a*(C+W)+b*C+z 0,?_⟩
  intro i hi
  rw [lin _ hi,fanScale,L i,R i]
  ring

/-- An additional equality criterion. For a polygon with at least four
vertices, strict positivity is required only on the chord joining the
neighbors of 0. All other diagonals may have zero weight. -/
theorem stress_zero_iff_affine (polygon : StrictPolygon p n) (e : Equilibrium p n σ)
    (diag : NonnegDiagonals n σ) (across : n = 2 ∨ 0 < σ 1 n) (z : FieldValues) :
    stressForm n σ z = 0 ↔ AffineOnVertices p n z := by
  obtain ⟨_,h⟩ := polygon.fan
  exact ⟨h.affine_of_zero e diag across,fun a => a.zero e⟩

theorem stress_negative (polygon : StrictPolygon p n) (e : Equilibrium p n σ)
    (diag : NonnegDiagonals n σ) (across : n = 2 ∨ 0 < σ 1 n)
    (nonaffine : ¬ AffineOnVertices p n z) : stressForm n σ z < 0 :=
  lt_of_le_of_ne (lemma_5_2 polygon e diag z)
    (fun eq => nonaffine ((stress_zero_iff_affine polygon e diag across z).mp eq))

end UltrametricPotentials.Moments
