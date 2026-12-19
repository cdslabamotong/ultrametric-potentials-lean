import SquareExact

/-! Draft 22, Section 6.3. Independent check of the formula in the paper.
    After building the supplied library, run from UltrametricPotentials
    lake env lean -DwarningAsError=true ../CheckSquare22.lean
    with this file next to CheckDraft22.lean. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.CheckSquare22
open Hull EligibleExamples

def Q : Set Plane := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1

theorem square_hull : region square = Q := by
  refine Set.Subset.antisymm SquareMixture.box ?_
  rintro ⟨s,t⟩ ⟨hs,ht⟩
  change s ∈ Set.Icc (0:ℝ) 1 at hs
  change t ∈ Set.Icc (0:ℝ) 1 at ht
  have three : (3 : Fin 4).val = 3 := by decide
  have u := edge_mem square 0 1 hs
  have v := edge_mem square 3 2 hs
  have m := between u v (EligibleGraph.mem_segment_iff.mpr ⟨t,ht,rfl⟩)
  convert m using 1
  ext <;> norm_num [interpolate,square,three]
  ring

def clip (s : ℝ) := min 1 (max 0 s)
def proj (x : Plane) : Plane := (clip x.1,clip x.2)

theorem clip_mem (s : ℝ) : clip s ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem clip_best (s : ℝ) {z : ℝ} (h : z ∈ Set.Icc (0:ℝ) 1) :
    (s-clip s)^2 ≤ (s-z)^2 := by
  rcases le_total s 0 with a|a
  · rw [clip,max_eq_left a,min_eq_right zero_le_one]
    apply sq_le_sq.mpr
    rw [abs_of_nonpos (sub_nonpos.mpr a),abs_of_nonpos (sub_nonpos.mpr (a.trans h.1))]
    linarith only [h.1]
  rw [clip,max_eq_right a]
  rcases le_total s 1 with b|b
  · rw [min_eq_right b,sub_self]
    simpa using sq_nonneg (s-z)
  rw [min_eq_left b]
  exact pow_le_pow_left₀ (sub_nonneg.mpr b) (sub_le_sub_left h.2 _) 2

theorem projection : Projects Q proj := by
  intro x
  exact ⟨⟨clip_mem _,clip_mem _⟩, fun _ hz =>
    add_le_add (clip_best _ hz.1) (clip_best _ hz.2)⟩

def w (x : Plane) (r : ℝ) : Fin 4 → ℝ :=
  ![1-x.1-x.2+r, x.1-r, r, x.2-r]

def paperField (z : Plane) (i : Fin 4) : ℝ :=
  let x := proj z
  (w x (max 0 (x.1+x.2-1)) i + w x (min x.1 x.2) i)/2

theorem agrees : paperField = SquareMixture.field := by
  have h : Projects (region square) proj := square_hull.symm ▸ projection
  have e := h.unique (region_convex square) (projects_hull square (by decide))
  unfold paperField SquareMixture.field
  rw [e]
  rfl

theorem paper_exact {b : Table 4} (hb : IsBottleneck square b) :
    IsExtension square b paperField ∧
    (∀ i, paperField (1/2,1/2) i = 1/4) ∧
    (∀ x y, Transport.W1 b (paperField x) (paperField y) =
      cutNorm b (paperField x - paperField y)) ∧
    IsLeast {C : ℝ | ∀ x y, cutNorm b (paperField x - paperField y) ≤ C * euclidean x y}
      (Real.sqrt 5 / 2) ∧
    IsLeast {C : ℝ | ∀ x y, Transport.W1 b (paperField x) (paperField y) ≤ C * euclidean x y}
      (Real.sqrt 5 / 2) := by
  rw [agrees]
  exact SquareMixture.exact_square hb

#print axioms UltrametricPotentials.CheckSquare22.paper_exact
end UltrametricPotentials.CheckSquare22
