import RimTransfer
/-! Return the glued solution to the original quotient. Keep the smaller-disk induction hypothesis explicit. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j k l m r a b : ℕ} {M : Model n} {H : Pattern n} {p : Config}
  {A B C : Arm (Fin (n+1))} {L R : Faces} {I J : Finset ℕ}
variable {Y : Type*} [MetricSpace Y] {T : Pattern m} {s : Part M a b T A}
    {v : Fin (n+1) → Y} {u : Fin (n+1) → Fin (n+1) → ℝ}
    {K t : ℝ} {J : Interpolation Y}

namespace Insertion
variable (g : Insertion M i j H)

theorem pullback {f : g.result.Space → Y} (hk : 0 ≤ K)
    (hf : Realizes g.result v u K J f) :
    ∃ G, Realizes M v u K J G ∧ g.SameRim G f := by
  obtain ⟨G,lip,rim⟩ := g.transfer_rim hk hf.lip
  refine ⟨G,⟨lip,?_,?_⟩,rim⟩
  · intro k hk
    obtain ⟨l,s⟩ : ∃ l, RimSide n k l := by
      rcases hk.eq_or_lt with e|h
      · exact ⟨0,.inr ⟨e,rfl⟩⟩
      exact ⟨k+1,.inl ⟨rfl,h⟩⟩
    have zero : edgePoint k l 0 = corner k := by funext x; simp [edgePoint]
    have e := rim k l s 0 ⟨le_rfl,zero_le_one⟩
    rw [zero] at e
    exact e.trans (hf.mark _ hk)
  intro k l s tight t ht
  have kl : k ≤ n ∧ l ≤ n := by rcases s with ⟨e,h⟩|⟨e,h⟩ <;> constructor <;> omega
  exact (rim k l s t ht).trans (hf.side _ _ s ((g.same k kl.1 l kl.2).symm.trans tight) t ht)

theorem glue_cases (d : Division g.result i j) (hk : 0 ≤ K)
    (l : ChildInput d.left u) (r : ChildInput d.right u)
    (ih : MetricCases (n-1) (place M.p) v u K J) :
    Solution M.pattern M.p v u K J := by
  obtain ⟨_,hf⟩ := (solution_iff (M:=g.result)).mp (d.glue_cases l r ih)
  obtain ⟨G,h,_⟩ := g.pullback hk hf
  exact (solution_iff (M:=M)).mpr ⟨G,h⟩

end Insertion

/-- Positive minimizer branch, conditional on the smaller positive cases. -/
theorem selected_glue {z : Presentation n} {δ cap w : Moments.Table}
    (input : LowerTable M δ) (winner : Winner δ cap w z)
    (pos : StrictFaces z.1.faces z.2) (size : 3 ≤ n)
    (weights : PositiveWeights n w) (ultra : UltraBounds n δ) (hk : 0 ≤ K)
    (ih : MetricCases (n-1) (place z.2) v (symbolTable n δ) K J) :
    Solution z.1 z.2 v (symbolTable n δ) K J := by
  obtain ⟨_,_,_,g,d,_,l,r⟩ := selected_inputs input winner pos size weights ultra
  exact g.glue_cases d hk l r ih

end UltrametricPotentials.Moments.Flip
