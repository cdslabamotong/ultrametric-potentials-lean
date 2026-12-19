import ArcCaps
/-! Draft 6, Section 5.2. The inherited lower bounds and the tight closing side on each positive piece. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j k l m r a b : ℕ} {M : Model n} {H : Pattern n} {p : Config}
  {A B C : Arm (Fin (n+1))} {L R : Faces} {I J : Finset ℕ}

variable {δ cap : Moments.Table}

namespace Division
variable (d : Division M i j)

include d in
theorem parent_length :
    cornerDist M.pattern.faces n M.p i j = length (M.p i) (M.p j) := by
  have jn := d.inner.bound
  obtain ⟨ij,I,f,l,r⟩ := d.inner.edge
  have hi := ij.le.trans jn
  rw [← M.dist_mark hi jn,
    M.tile_dist f ((M.mark_tile hi).mpr l) ((M.mark_tile jn).mpr r),M.dev_mark hi,M.dev_mark jn]

/-- Both directed closing sides realize the same parent distance. -/
theorem seam_lengths :
    cornerDist d.first.faces (j-i) d.left.child.p (j-i) 0 =
      cornerDist M.pattern.faces n M.p i j ∧
    cornerDist d.second.faces (n+1-(j-i)) d.right.child.p (n+1-(j-i)) 0 =
      cornerDist M.pattern.faces n M.p i j := by
  rw [d.parent_length]
  exact ⟨d.left.closing_length,d.right.closing_length.trans (length_symmetric _ _)⟩

theorem tight_lengths (tight : cornerDist M.pattern.faces n M.p i j = δ i j) :
    cornerDist d.first.faces (j-i) d.left.child.p 0 (j-i) = δ i j ∧
    cornerDist d.second.faces (n+1-(j-i)) d.right.child.p 0 (n+1-(j-i)) = δ i j ∧
    cornerDist d.first.faces (j-i) d.left.child.p (j-i) 0 = δ i j ∧
    cornerDist d.second.faces (n+1-(j-i)) d.right.child.p (n+1-(j-i)) 0 = δ i j := by
  have eq := d.parent_length.symm.trans tight
  exact ⟨d.left.base_length.trans eq,d.right.base_length.trans ((length_symmetric _ _).trans eq),
    d.seam_lengths.1.trans tight,d.seam_lengths.2.trans tight⟩

theorem closing_tests (sym : δ i j = δ j i)
    (tight : cornerDist M.pattern.faces n M.p i j = δ i j) :
    cornerDist d.first.faces (j-i) d.left.child.p (j-i) 0 = alongArc n i δ (j-i) 0 ∧
    cornerDist d.second.faces (n+1-(j-i)) d.right.child.p (n+1-(j-i)) 0 =
      alongArc n j δ (n+1-(j-i)) 0 := by
  have eq := d.parent_length.symm.trans tight
  exact ⟨d.left.closing_tight sym eq,
    d.right.closing_tight sym.symm ((length_symmetric _ _).trans (eq.trans sym))⟩

/-- The complete restricted distance tables. -/
theorem tables :
    SameTable (j-i) (cornerDist d.first.faces (j-i) d.left.child.p)
      (alongArc n i (cornerDist M.pattern.faces n M.p)) ∧
    SameTable (n+1-(j-i)) (cornerDist d.second.faces (n+1-(j-i)) d.right.child.p)
      (alongArc n j (cornerDist M.pattern.faces n M.p)) :=
  ⟨fun _ hk _ hl => d.left.corner_eq d.left_isometry hk hl,
   fun _ hk _ hl => d.right.corner_eq d.right_isometry hk hl⟩

theorem inherited (old : Within n δ cap (cornerDist M.pattern.faces n M.p))
    (sym : ∀ k ≤ n, ∀ l ≤ n, δ k l = δ l k)
    (tight : cornerDist M.pattern.faces n M.p i j = δ i j) :
    Admissible d.first (alongArc n i δ) (arcCaps n i (j-i) δ cap) d.left.child.p ∧
    Admissible d.second (alongArc n j δ) (arcCaps n j (n+1-(j-i)) δ cap) d.right.child.p := by
  have eq := d.parent_length.symm.trans tight
  have rev := sym i (d.inner.edge.1.le.trans d.inner.bound) j d.inner.bound
  exact ⟨d.left.admissible d.left_isometry old sym eq,
    d.right.admissible d.right_isometry old sym ((length_symmetric _ _).trans (eq.trans rev))⟩

end Division

/-- Task C2 in the manuscript's lower-bound convention. No symmetry or
ultrametric inequality is needed for the comparison and common value. -/
theorem task_C2 (d : Division M i j) (lower : LowerTable M δ)
    (tight : cornerDist M.pattern.faces n M.p i j = δ i j) :
    LowerTable d.left.child (alongArc n i δ) ∧
    LowerTable d.right.child (alongArc n j δ) ∧
    cornerDist d.first.faces (j-i) d.left.child.p (j-i) 0 = δ i j ∧
    cornerDist d.second.faces (n+1-(j-i)) d.right.child.p (n+1-(j-i)) 0 = δ i j :=
  ⟨d.left.lower lower,d.right.lower lower,d.seam_lengths.1.trans tight,d.seam_lengths.2.trans tight⟩

/-- Bundle the data required after compact selection. Like Within, the
bounds on distinct corners use only increasing pairs. -/
structure Inherited (d : Division M i j) (δ cap : Moments.Table) : Prop where
  parent : Within n δ cap (cornerDist M.pattern.faces n M.p)
  tight : cornerDist M.pattern.faces n M.p i j = δ i j
  left : Admissible d.first (alongArc n i δ) (arcCaps n i (j-i) δ cap) d.left.child.p
  right : Admissible d.second (alongArc n j δ) (arcCaps n j (n+1-(j-i)) δ cap) d.right.child.p
  leftUltra : UltraBounds (j-i) (alongArc n i δ)
  rightUltra : UltraBounds (n+1-(j-i)) (alongArc n j δ)
  leftClose : cornerDist d.first.faces (j-i) d.left.child.p (j-i) 0 = alongArc n i δ (j-i) 0
  rightClose : cornerDist d.second.faces (n+1-(j-i)) d.right.child.p (n+1-(j-i)) 0 =
    alongArc n j δ (n+1-(j-i)) 0

theorem Division.inherit_bounds (d : Division M i j)
    (old : Within n δ cap (cornerDist M.pattern.faces n M.p)) (ultra : UltraBounds n δ)
    (tight : cornerDist M.pattern.faces n M.p i j = δ i j) : Inherited d δ cap := by
  have ij := ultra.1 i (d.inner.edge.1.le.trans d.inner.bound) j d.inner.bound
  obtain ⟨l,r⟩ := d.inherited old ultra.1 tight
  obtain ⟨x,y⟩ := d.closing_tests ij tight
  exact ⟨old,tight,l,r,d.left.restrict_ultra ultra,d.right.restrict_ultra ultra,x,y⟩

end UltrametricPotentials.Moments.Flip
