import WPaths
/-! Equivalence with the ordinary infimum over continuous rectifiable
curves on the unit interval. A partition starts at zero and is extended
by appending any weakly later time. Repeated times add zero length. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Wolenski
open Set Moments.Perturb
open scoped Classical

inductive SumAlong (f : ℝ → Plane) : ℝ → ℝ → Prop
  | start : SumAlong f 0 0
  | step {s t l : ℝ} : SumAlong f s l → s ≤ t →
      SumAlong f t (l + length (f s) (f t))

def sums (f : ℝ → Plane) (t : ℝ) : Set ℝ := {l | SumAlong f t l}

def lengthsOn (R : Region) (x y : Plane) : Set ℝ :=
  {l | ∃ f : ℝ → Plane, ContinuousOn f (Icc 0 1) ∧ MapsTo f (Icc 0 1) R ∧
    f 0 = x ∧ f 1 = y ∧ BddAbove (sums f 1) ∧ sSup (sums f 1) = l}

/-- Used on pairs of points in the region. -/
def pathDist (R : Region) (x y : Plane) : ℝ := sInf (lengthsOn R x y)
variable {R : Region} {x y : Plane} {L : ℝ} {f : ℝ → Plane}

theorem SumAlong.nonneg {t l} (p : SumAlong f t l) : 0 ≤ t := by
  induction p with
  | start => exact le_rfl
  | step _ le ih => exact ih.trans le

theorem SumAlong.budget {t l} (p : SumAlong f t l) (ht : t ≤ 1) (c : ℝ → ℝ)
    (le : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 → length (f u) (f v) ≤ c v - c u) :
    l ≤ c t - c 0 := by
  induction p with
  | start => simp
  | @step s t l q e ih => linarith only [ih (e.trans ht),le s t q.nonneg e ht]

theorem Cost.curve (p : Cost R x y L) : ∃ l ∈ lengthsOn R x y, l ≤ L := by
  obtain ⟨a,b,f,c,ab,hf,m,rfl,rfl,k,h⟩ := p
  let τ := fun t => a + t * (b-a)
  have inc : Monotone τ := by
    intro s t st
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right st (sub_nonneg.mpr ab))
  have p0 : τ 0 = a := by simp [τ]
  have p1 : τ 1 = b := by simp [τ]
  have mp : MapsTo τ (Icc 0 1) (Icc a b) := fun _ hm =>
    ⟨p0.ge.trans (inc hm.1),(inc hm.2).trans p1.le⟩
  have bound : L ∈ upperBounds (sums (f ∘ τ) 1) := by
    intro l hl
    have dp := SumAlong.budget hl le_rfl (c ∘ τ) (fun s t a e b =>
      h _ _ (p0.ge.trans (inc a)) (inc e) ((inc b).trans p1.le))
    simpa only [Function.comp_apply,p0,p1] using dp.trans
      (show (c ∘ τ) 1 - (c ∘ τ) 0 ≤ L by simp only [Function.comp_apply,p0,p1]; exact k)
  have n : (sums (f ∘ τ) 1).Nonempty := ⟨_,SumAlong.start.step zero_le_one⟩
  exact ⟨_,⟨f ∘ τ,hf.comp (by unfold τ; fun_prop) mp,m.comp mp,
    congrArg f p0,congrArg f p1,⟨L,bound⟩,rfl⟩,csSup_le n bound⟩

theorem curve_cost (p : L ∈ lengthsOn R x y) : Cost R x y L := by
  obtain ⟨f,c,m,rfl,rfl,bdd,rfl⟩ := p
  have ne (t : ℝ) (ht : 0 ≤ t) : (sums f t).Nonempty := ⟨_,SumAlong.start.step ht⟩
  have bd (t : ℝ) (ht : t ≤ 1) : BddAbove (sums f t) := by
    obtain ⟨M,hm⟩ := bdd
    exact ⟨M,fun l w => (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
      (hm (SumAlong.step w ht))⟩
  refine ⟨0,1,f,fun t => sSup (sums f t),zero_le_one,c,m,rfl,rfl,?_,?_⟩
  · exact sub_le_self _ (le_csSup (bd 0 zero_le_one) SumAlong.start)
  intro s t a e b
  rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
  exact csSup_le (ne s a) fun _ w => le_sub_iff_add_le.mpr
    (le_csSup (bd t b) (SumAlong.step w e))

theorem pathDist_eq (h : Built R) (a : x ∈ R) (b : y ∈ R) : pathDist R x y = d R x y := by
  obtain ⟨l,p⟩ := h.finite a b
  obtain ⟨_,q,_⟩ := p.curve
  have bd : BddBelow (lengthsOn R x y) := ⟨length x y,fun _ m => (curve_cost m).lower⟩
  apply le_antisymm
  · apply le_csInf (h.finite a b)
    intro L hl
    obtain ⟨_,m,e⟩ := Cost.curve hl
    exact (csInf_le bd m).trans e
  exact le_csInf ⟨_,q⟩ fun _ m => (curve_cost m).bound

theorem chord_dist (h : Built R) (sub : segment ℝ x y ⊆ R) :
    pathDist R x y = length x y := by
  have a := sub (left_mem_segment _ _ _)
  have b := sub (right_mem_segment _ _ _)
  rw [pathDist_eq h a b]
  exact le_antisymm (line_cost sub).bound (h.lower a b)

theorem chord_speed (h : Built R) (sub : segment ℝ x y ⊆ R)
    (s t : ℝ) (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ 1) :
    pathDist R (interpolate x y s) (interpolate x y t) = (t-s)*pathDist R x y := by
  have ss : segment ℝ (interpolate x y s) (interpolate x y t) ⊆ R :=
    ((convex_segment (𝕜 := ℝ) x y).segment_subset
      (EligibleGraph.mem_segment_iff.mpr ⟨s,⟨hs,st.trans ht⟩,rfl⟩)
      (EligibleGraph.mem_segment_iff.mpr ⟨t,⟨hs.trans st,ht⟩,rfl⟩)).trans sub
  rw [chord_dist h ss,chord_dist h sub]
  exact segment_length x y st
end UltrametricPotentials.Wolenski
