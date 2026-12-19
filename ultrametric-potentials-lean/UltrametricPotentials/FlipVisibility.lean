import RestoreNumbering
/-! Preserve the marked metric and hence visibility upon returning to a
numbered presentation. The two quotient types need not be definitionally equal. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j a b c d : ℕ} {M : Model n} {s t u : ℝ} {U V : Set M.Space}
variable {A B : Arm (Fin (n+1))} {S T : Disk (Fin (n+1))} {K H : Pattern n} {q : Config}

variable {X Y : Plane}

theorem Steps.table (r : Steps X Y (place q) (outer (index n) n A) (outer (index n) n B))
    (old : Code (index n) 0 n K.faces A) (new : Code (index n) 0 n H.faces B) :
    SameTable n (cornerDist K.faces n q) (cornerDist H.faces n q) := by
  intro a ha b hb
  have l := route_bound new (.stay _) (r.preserve.mp (reference_map K q old)) (index n a) (index n b)
  have u := route_bound old (.stay _) (r.preserve.mpr (reference_map H q new)) (index n a) (index n b)
  rw [ref_dist] at l u
  simp only [index,min_eq_left ha,min_eq_left hb] at l u
  exact le_antisymm l u

theorem Steps.strict_faces (r : Steps X Y (place q) (outer (index n) n A) (outer (index n) n B))
    (old : Code (index n) 0 n K.faces A) (new : Code (index n) 0 n H.faces B)
    (pos : StrictFaces K.faces q) : StrictFaces H.faces q :=
  (strict_index H q).mp (new.strict (r.positive (outer_positive old pos)).1)

theorem clear_transfer {N : Model n} (hi : i ≤ n) (hj : j ≤ n)
    (same : SameTable n (cornerDist M.pattern.faces n M.p) (cornerDist N.pattern.faces n N.p))
    (clear : Clear M.marks (M.mark i) (M.mark j)) : Clear N.marks (N.mark i) (N.mark j) := by
  intro z mem bt
  obtain ⟨a,ha,rfl⟩ := N.mem_marks.mp mem
  have eq (x) (hx : x ≤ n) (y) (hy : y ≤ n) :
      dist (M.mark x) (M.mark y) = dist (N.mark x) (N.mark y) := by
    rw [M.dist_mark hx hy,N.dist_mark hx hy,same x hx y hy]
  apply clear _ (M.mark_mem ha)
  exact ⟨fun h => bt.1 (congrArg N.mark (M.distinct ha hi h)),
    fun h => bt.2.1 (congrArg N.mark (M.distinct ha hj h)),
    by rw [eq i hi j hj,eq i hi a ha,eq a ha j hj]; exact bt.2.2⟩

theorem visible_transfer {N : Model n} (gap : i+1 < j) (jn : j ≤ n) (off : 0 < i ∨ j < n)
    (same : SameTable n (cornerDist M.pattern.faces n M.p) (cornerDist N.pattern.faces n N.p))
    (visible : VisibleDiagonal M.dev M.marks M.mark n i j) :
    VisibleDiagonal N.dev N.marks N.mark n i j :=
  (N.indexed.visible_iff gap jn off).mpr (clear_transfer (M:=M) (N:=N) (by omega) jn same
    ((M.indexed.visible_iff gap jn off).mp visible))

theorem missing_of_clear (ij : i < j) (jn : j ≤ n)
    (clear : Clear M.marks (M.mark i) (M.mark j)) (absent : ¬ Link M.pattern.faces i j) :
    Missing M i j := by
  have gap : i+1 < j := by
    by_contra! e
    have eq : j = i+1 := by omega
    subst j
    exact absent ⟨ij,M.pattern.split.chain M.pattern.size (Nat.zero_le i) jn⟩
  have off : 0 < i ∨ j < n := by
    by_contra! e
    have hi : i = 0 := by omega
    have hj : j = n := by omega
    rw [hi,hj] at absent
    exact absent M.triangulation.root
  exact ⟨ij,jn,(M.indexed.visible_iff gap jn off).mpr clear,absent⟩

end UltrametricPotentials.Moments.Flip

