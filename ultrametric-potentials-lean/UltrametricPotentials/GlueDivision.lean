import OuterTraces
/-! Draft 6, Section 5.2. Glue two prescribed maps in the intrinsic metric, then pass to the existential formulation. -/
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

/-- Task C3 for fixed witnesses. Uniqueness is relative to the two supplied
maps, with no uniqueness assumption on the extension problem itself. -/
theorem task_C3 (d : Division M i j) (l : ChildInput d.left u) (r : ChildInput d.right u)
    {f : d.left.child.Space → Y} {g : d.right.child.Space → Y}
    (lf : Realizes d.left.child (d.left.values v) (d.left.bounds u) K J f)
    (rg : Realizes d.right.child (d.right.values v) (d.right.bounds u) K J g) :
    ∃! F, d.Pastes f g F ∧ Realizes M v u K J F ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, F (M.put (edgePoint i j t)) =
        J.path (v (index n i)) (v (index n j)) t := by
  obtain ⟨F,h⟩ := d.paste_exists (d.compatible l r lf rg)
  exact ⟨F,⟨h,d.realizes_paste h lf rg,fun _ ht => d.seam_trace h l lf ht⟩,
    fun _ z => d.paste_unique z.1 h⟩

theorem Division.glue (d : Division M i j) (l : ChildInput d.left u) (r : ChildInput d.right u)
    (left : Solution d.first d.left.child.p (d.left.values v) (d.left.bounds u) K J)
    (right : Solution d.second d.right.child.p (d.right.values v) (d.right.bounds u) K J) :
    Solution M.pattern M.p v u K J := by
  obtain ⟨_,lf⟩ := (solution_iff (M:=d.left.child)).mp left
  obtain ⟨_,rg⟩ := (solution_iff (M:=d.right.child)).mp right
  obtain ⟨F,⟨_,h,_⟩,_⟩ := task_C3 d l r lf rg
  exact (solution_iff (M:=M)).mpr ⟨F,h⟩

theorem Division.glue_cases (d : Division M i j)
    (l : ChildInput d.left u) (r : ChildInput d.right u)
    (ih : MetricCases (n-1) (place M.p) v u K J) : Solution M.pattern M.p v u K J :=
  d.glue l r (l.apply_cases ih) (r.apply_cases ih)

/-- The induction step on a disk with an existing tight interior edge. -/
theorem glue_tight (d : Division M i j)
    (lower : ∀ x y, u x y ≤ cornerDist M.pattern.faces n M.p x.val y.val)
    (sym : ∀ x y, u x y = u y x)
    (tight : cornerDist M.pattern.faces n M.p i j = u (index n i) (index n j))
    (ih : MetricCases (n-1) (place M.p) v u K J) : Solution M.pattern M.p v u K J := by
  obtain ⟨l,r⟩ := d.inputs lower sym tight
  exact d.glue_cases l r ih

end UltrametricPotentials.Moments.Flip
