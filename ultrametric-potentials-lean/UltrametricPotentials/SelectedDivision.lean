import TightDivision
/-! Connect the metric comparison to insertion, compact selection and the full table used by induction. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j k l m r a b : ℕ} {M : Model n} {H : Pattern n} {p : Config}
  {A B C : Arm (Fin (n+1))} {L R : Faces} {I J : Finset ℕ}

variable {δ cap w : Moments.Table} {z : Presentation n}

theorem along_same (h : SameTable n δ cap) (ha : a ≤ n) (hm : m ≤ n) :
    SameTable m (alongArc n a δ) (alongArc n a cap) :=
  fun _ hk _ hl => h _ (around_bound ha (hk.trans hm)) _ (around_bound ha (hl.trans hm))

/-- Compare with the original presentation, before any insertion flips. -/
theorem Insertion.original_tables (g : Insertion M i j H) (d : Division g.result i j) :
    SameTable (j-i) (cornerDist d.first.faces (j-i) d.left.child.p)
      (alongArc n i (cornerDist M.pattern.faces n M.p)) ∧
    SameTable (n+1-(j-i)) (cornerDist d.second.faces (n+1-(j-i)) d.right.child.p)
      (alongArc n j (cornerDist M.pattern.faces n M.p)) := by
  have l := along_same g.same d.left.start d.left.smaller.le
  have r := along_same g.same d.right.start d.right.smaller.le
  exact ⟨fun k hk u hu => (d.tables.1 k hk u hu).trans (l k hk u hu).symm,
    fun k hk u hu => (d.tables.2 k hk u hu).trans (r k hk u hu).symm⟩

theorem Insertion.tight_after (g : Insertion M i j H)
    (tight : cornerDist M.pattern.faces n M.p i j = δ i j) :
    cornerDist H.faces n M.p i j = δ i j := by
  have jn := g.result.link_bound g.edge
  exact (g.same i (g.edge.1.le.trans jn) j jn).symm.trans tight

theorem Insertion.task_C2 (g : Insertion M i j H) (d : Division g.result i j)
    (lower : LowerTable M δ) (tight : cornerDist M.pattern.faces n M.p i j = δ i j) :
    LowerTable d.left.child (alongArc n i δ) ∧
    LowerTable d.right.child (alongArc n j δ) ∧
    cornerDist d.first.faces (j-i) d.left.child.p (j-i) 0 = δ i j ∧
    cornerDist d.second.faces (n+1-(j-i)) d.right.child.p (n+1-(j-i)) 0 = δ i j :=
  Flip.task_C2 d (g.lower lower) (g.tight_after tight)

theorem Insertion.inherited (g : Insertion M i j H) (d : Division g.result i j)
    (old : Within n δ cap (cornerDist M.pattern.faces n M.p)) (ultra : UltraBounds n δ)
    (tight : cornerDist M.pattern.faces n M.p i j = δ i j) :
    Inherited d δ cap :=
  d.inherit_bounds (g.within old) ultra (g.tight_after tight)

/-- No extra diagonal-entry assumption is needed for admissibility in
the sense of the compact selection theorem. -/
theorem selected_C2 (winner : Winner δ cap w z) (pos : StrictFaces z.1.faces z.2)
    (size : 3 ≤ n) (weights : PositiveWeights n w) (ultra : UltraBounds n δ) :
    let M := Model.mk z.1 z.2 pos
    ∃ i j H, ∃ g : Insertion M i j H, ∃ d : Division g.result i j,
      Inherited d δ cap ∧ cornerDist z.1.faces n z.2 i j = δ i j := by
  obtain ⟨i,j,H,g,⟨d⟩,t,_⟩ := selected_split winner pos size weights ultra
  have hi := d.inner.edge.1.le.trans d.inner.bound
  exact ⟨i,j,H,g,d,d.inherit_bounds (g.within winner.bounds) ultra t,
    (g.same i hi j d.inner.bound).trans t⟩

theorem Inherited.full_lower {d : Division M i j} (h : Inherited d δ cap)
    (ultra : UltraBounds n δ) (diag : ∀ k ≤ n, δ k k ≤ 0) :
    LowerTable d.left.child (alongArc n i δ) ∧ LowerTable d.right.child (alongArc n j δ) := by
  have orig := lower_of_within (M:=M) h.parent ultra.1 diag
  exact ⟨d.left.lower orig,d.right.lower orig⟩

/-- The source disk already has the full lower bounds. Its diagonal entries
transfer to the winner independently of the choice of minimizing pattern. -/
theorem selected_from_input (input : LowerTable M δ)
    (winner : Winner δ cap w z) (pos : StrictFaces z.1.faces z.2)
    (size : 3 ≤ n) (weights : PositiveWeights n w) (ultra : UltraBounds n δ) :
    let Z := Model.mk z.1 z.2 pos
    ∃ i j H, ∃ g : Insertion Z i j H, ∃ d : Division g.result i j,
      Inherited d δ cap ∧
      LowerTable d.left.child (alongArc n i δ) ∧
      LowerTable d.right.child (alongArc n j δ) ∧
      cornerDist d.first.faces (j-i) d.left.child.p (j-i) 0 = δ i j ∧
      cornerDist d.second.faces (n+1-(j-i)) d.right.child.p (n+1-(j-i)) 0 = δ i j := by
  obtain ⟨i,j,H,g,d,h,_⟩ := selected_C2 winner pos size weights ultra
  obtain ⟨l,r⟩ := h.full_lower ultra (fun _ hk => input.diagonal hk)
  exact ⟨i,j,H,g,d,h,l,r,d.seam_lengths.1.trans h.tight,d.seam_lengths.2.trans h.tight⟩

end UltrametricPotentials.Moments.Flip
