import SelectedDivision
/-! The hypotheses in Reduce.MetricCases and the directed closing-side test in Reduce.Solution. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j k l m r a b : ℕ} {M : Model n} {H : Pattern n} {p : Config}
  {A B C : Arm (Fin (n+1))} {L R : Faces} {I J : Finset ℕ}

variable {T : Pattern m} {δ cap : Moments.Table} {u : Fin (n+1) → Fin (n+1) → ℝ}

/-- The last test is exactly the antecedent of the prescribed trace on m to 0.
The target values do not enter this condition. -/
structure ChildInput (s : Part M a b T A) (u : Fin (n+1) → Fin (n+1) → ℝ) : Prop where
  smaller : m ≤ n-1
  positive : StrictFaces T.faces (place M.p ∘ visit n a)
  lower : ∀ k ≤ m, ∀ l ≤ m, u (visit n a k) (visit n a l) ≤
    cornerDist T.faces m (place M.p ∘ visit n a) k l
  tight : cornerDist T.faces m (place M.p ∘ visit n a) m 0 =
    u (visit n a (index m m).val) (visit n a (index m 0).val)

theorem Part.input (s : Part M a b T A)
    (lower : ∀ x y, u x y ≤ cornerDist M.pattern.faces n M.p x.val y.val)
    (close : length (M.p a) (M.p b) = u (index n b) (index n a)) :
    ChildInput s u := by
  refine ⟨by have := s.smaller; omega,s.positive,fun _ hk _ hl => s.lower_symbols lower hk hl,?_⟩
  have last : (index m m).val = m := min_self _
  have first : (index m 0).val = 0 := min_eq_left (Nat.zero_le _)
  rw [last,first,s.last,visit_zero s.start,s.closing_length,close]

theorem Division.inputs (d : Division M i j)
    (lower : ∀ x y, u x y ≤ cornerDist M.pattern.faces n M.p x.val y.val)
    (sym : ∀ x y, u x y = u y x)
    (tight : cornerDist M.pattern.faces n M.p i j = u (index n i) (index n j)) :
    ChildInput d.left u ∧ ChildInput d.right u := by
  have h := d.parent_length.symm.trans tight
  exact ⟨d.left.input lower (h.trans (sym _ _)),d.right.input lower ((length_symmetric _ _).trans h)⟩

/-- A type check against the existing induction interface. This result
uses an explicit hypothesis for all smaller positive disks. -/
theorem ChildInput.apply_cases {Y : Type*} [MetricSpace Y] {v : Fin (n+1) → Y}
    {K : ℝ} {J : Interpolation Y} {s : Part M a b T A}
    (h : ChildInput s u) (ih : MetricCases (n-1) (place M.p) v u K J) :
    Solution T (place M.p ∘ visit n a) (fun k => v (visit n a k.val))
      (fun k l => u (visit n a k.val) (visit n a l.val)) K J :=
  ih m h.smaller T (visit n a) h.positive h.lower

def symbolTable (n : ℕ) (δ : Moments.Table) (x y : Fin (n+1)) := δ x.val y.val

theorem Inherited.inputs {d : Division M i j} (h : Inherited d δ cap)
    (ultra : UltraBounds n δ) (diag : ∀ k ≤ n, δ k k ≤ 0) :
    ChildInput d.left (symbolTable n δ) ∧ ChildInput d.right (symbolTable n δ) := by
  have lb := lower_of_within (M:=M) h.parent ultra.1 diag
  have hi := d.inner.edge.1.le.trans d.inner.bound
  apply d.inputs
  · exact fun x y => lb _ (Nat.le_of_lt_succ x.isLt) _ (Nat.le_of_lt_succ y.isLt)
  · exact fun x y => ultra.1 _ (Nat.le_of_lt_succ x.isLt) _ (Nat.le_of_lt_succ y.isLt)
  simpa only [symbolTable,index,min_eq_left hi,min_eq_left d.inner.bound] using h.tight

theorem selected_inputs {z : Presentation n} {w : Moments.Table} (input : LowerTable M δ)
    (winner : Winner δ cap w z) (pos : StrictFaces z.1.faces z.2)
    (size : 3 ≤ n) (weights : PositiveWeights n w) (ultra : UltraBounds n δ) :
    let Z := Model.mk z.1 z.2 pos
    ∃ i j H, ∃ g : Insertion Z i j H, ∃ d : Division g.result i j,
      Inherited d δ cap ∧ ChildInput d.left (symbolTable n δ) ∧
      ChildInput d.right (symbolTable n δ) := by
  obtain ⟨i,j,H,g,d,h,_⟩ := selected_C2 winner pos size weights ultra
  exact ⟨i,j,H,g,d,h,h.inputs ultra (fun _ hk => input.diagonal hk)⟩

end UltrametricPotentials.Moments.Flip
