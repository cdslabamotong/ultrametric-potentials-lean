import DiskCoordinates
import InsertionGluing
/-! The sharp gluing theorem in the manuscript's common probability coordinates. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j k l m r a b : ℕ} {M : Model n} {H : Pattern n} {p : Config}
  {A B C : Arm (Fin (n+1))} {L R : Faces} {I J : Finset ℕ}
variable {q : ℕ} {D : LabelMetric q}
variable {lab : Fin (n+1) → Fin q} {φ : M.Space → Weights q}
open MassVector

def Part.labels {T : Pattern m} (_s : Part M a b T A)
    (lab : Fin (n+1) → Fin q) : Fin (m+1) → Fin q := fun x => lab (visit n a x.val)

/-- Both maps are given in the same label coordinates. The only restrictions
on the labeling come from the distance hypotheses. -/
theorem glue_coordinates (d : Division M i j)
    (lower : ∀ x y, costs D lab x y ≤ cornerDist M.pattern.faces n M.p x.val y.val)
    (tight : cornerDist M.pattern.faces n M.p i j = costs D lab (index n i) (index n j))
    {f : d.left.child.Space → Weights q} {g : d.right.child.Space → Weights q}
    (lf : CoordinateMap d.left.child D (d.left.labels lab) f)
    (rg : CoordinateMap d.right.child D (d.right.labels lab) g) :
    ∃! φ : M.Space → Weights q, CoordinateMap M D lab φ ∧
      (∀ x, φ (d.left.embed x) = f x) ∧ (∀ y, φ (d.right.embed y) = g y) ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, φ (M.put (edgePoint i j t)) =
        lineWeights (lab (index n i)) (lab (index n j)) t := by
  obtain ⟨l,r⟩ := d.inputs lower (fun x y => D.ultra.symm _ _) tight
  obtain ⟨F,⟨h,hF,trace⟩,_⟩ := task_C3 (v:=targets D lab) (J:=MassVector.affine D)
    (K:=diskK) d l r (f:=lf.lift) (g:=rg.lift) lf.realizes rg.realizes
  refine ⟨fun z => (F z).weights,⟨hF.coordinates,fun x => congrArg weights (h.1 x),
    fun y => congrArg weights (h.2 y),?_⟩,?_⟩
  · intro t ht
    dsimp only
    rw [trace t ht]
    exact funext (MassVector.blend_apply _ _ ht)
  intro ψ hp
  funext z
  rcases d.cases_point z with ⟨x,rfl⟩|⟨y,rfl⟩
  · exact (hp.2.1 x).trans (congrArg weights (h.1 x)).symm
  exact (hp.2.2.1 y).trans (congrArg weights (h.2 y)).symm

/-- Use an inserted edge, then return to the original disk with the
entire boundary restriction of the glued map. -/
theorem Insertion.glue_coordinates (s : Insertion M i j H) (d : Division s.result i j)
    (lower : ∀ x y, costs D lab x y ≤ cornerDist M.pattern.faces n M.p x.val y.val)
    (tight : cornerDist M.pattern.faces n M.p i j = costs D lab (index n i) (index n j))
    {f : d.left.child.Space → Weights q} {g : d.right.child.Space → Weights q}
    (lf : CoordinateMap d.left.child D (d.left.labels lab) f)
    (rg : CoordinateMap d.right.child D (d.right.labels lab) g) :
    ∃ φ ψ, CoordinateMap M D lab φ ∧ CoordinateMap s.result D lab ψ ∧
      (∀ x, ψ (d.left.embed x) = f x) ∧ (∀ y, ψ (d.right.embed y) = g y) ∧
      ∀ k l, RimSide n k l → ∀ t ∈ Set.Icc (0:ℝ) 1,
        φ (M.put (edgePoint k l t)) = ψ (s.result.put (edgePoint k l t)) := by
  have hi := d.inner.edge.1.le.trans d.inner.bound
  obtain ⟨ψ,⟨h,a,b,_⟩,_⟩ := Flip.glue_coordinates d
    (fun x y => (lower x y).trans_eq
      (s.same _ (Nat.le_of_lt_succ x.isLt) _ (Nat.le_of_lt_succ y.isLt)))
    ((s.same _ hi _ d.inner.bound).symm.trans tight) lf rg
  obtain ⟨F,hF,rim⟩ := s.pullback diskK_pos.le h.realizes
  exact ⟨_,ψ,hF.coordinates,h,a,b,fun k l side t ht => congrArg weights (rim _ _ side t ht)⟩

end UltrametricPotentials.Moments.Flip
