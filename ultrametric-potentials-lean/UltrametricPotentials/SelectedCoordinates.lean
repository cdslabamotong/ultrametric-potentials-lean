import CoordinateGluing
/-! The positive minimizer branch in probability coordinates, from the smaller positive cases alone. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j k l m r a b : ℕ} {M : Model n} {H : Pattern n} {p : Config}
  {A B C : Arm (Fin (n+1))} {L R : Faces} {I J : Finset ℕ}
variable {q : ℕ} {D : LabelMetric q}

/-- The compact selection problem indexes occurrences by natural numbers. -/
def occurrenceCosts (D : LabelMetric q) (lab : Fin (n+1) → Fin q) : Moments.Table :=
  fun i j => costs D lab (index n i) (index n j)

theorem occurrence_ultra (D : LabelMetric q) (lab : Fin (n+1) → Fin q) :
    UltraBounds n (occurrenceCosts D lab) :=
  ⟨fun _ _ _ _ => D.ultra.symm _ _,fun _ _ _ _ _ _ => D.ultra.tri _ _ _⟩

theorem occurrence_index (x : Fin (n+1)) : index n x.val = x :=
  Fin.ext (min_eq_left (Nat.le_of_lt_succ x.isLt))

/-- Use the same label space for all smaller disks. -/
def SmallerCoordinates (n : ℕ) (D : LabelMetric q) : Prop :=
  ∀ m < n, ∀ (M : Model m) (lab : Fin (m+1) → Fin q),
    (∀ x y, costs D lab x y ≤ cornerDist M.pattern.faces m M.p x.val y.val) →
    ∃ φ, CoordinateMap M D lab φ

theorem selected_coordinates {z : Presentation n} {cap w : Moments.Table}
    (lab : Fin (n+1) → Fin q)
    (winner : Winner (occurrenceCosts D lab) cap w z)
    (pos : StrictFaces z.1.faces z.2) (size : 3 ≤ n)
    (weights : PositiveWeights n w) (ih : SmallerCoordinates n D) :
    ∃ φ, CoordinateMap (Model.mk z.1 z.2 pos) D lab φ := by
  let Z := Model.mk z.1 z.2 pos
  have ultra := occurrence_ultra D lab
  obtain ⟨i,j,H,s,d,_,tight⟩ := selected_C2 winner pos size weights ultra
  have ok := lower_of_within (M:=Z) winner.bounds ultra.1 (fun _ _ => (D.ultra.diag _).le)
  have lower (x y : Fin (n+1)) :
      costs D lab x y ≤ cornerDist Z.pattern.faces n Z.p x.val y.val := by
    simpa only [occurrenceCosts,occurrence_index] using
      ok _ (Nat.le_of_lt_succ x.isLt) _ (Nat.le_of_lt_succ y.isLt)
  have inserted (x y : Fin (n+1)) :
      costs D lab x y ≤ cornerDist s.result.pattern.faces n s.result.p x.val y.val :=
    (lower x y).trans_eq (s.same _ (Nat.le_of_lt_succ x.isLt) _ (Nat.le_of_lt_succ y.isLt))
  obtain ⟨f,hf⟩ := ih _ d.left.smaller d.left.child (d.left.labels lab) (fun x y =>
    d.left.lower_symbols inserted (Nat.le_of_lt_succ x.isLt) (Nat.le_of_lt_succ y.isLt))
  obtain ⟨g,hg⟩ := ih _ d.right.smaller d.right.child (d.right.labels lab) (fun x y =>
    d.right.lower_symbols inserted (Nat.le_of_lt_succ x.isLt) (Nat.le_of_lt_succ y.isLt))
  obtain ⟨φ,_,h,_⟩ := s.glue_coordinates d lower tight hf hg
  exact ⟨φ,h⟩

end UltrametricPotentials.Moments.Flip
