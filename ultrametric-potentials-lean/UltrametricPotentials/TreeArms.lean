import TreeSlots
import ExposePair

/-! Construct a binary polygon arm, using the existing disk language.
The symbols are site indices. Positions in the arm, even ones with the
same symbol, are separate corner occurrences. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Assembly
open Delaunay Dual Finset
open scoped Classical
variable {n : ℕ} {p : Sites n} {b : Table n} {F : Finset (Set (Fin n))}
  {A B C X Y : Face F} {i j k x y : Fin n} {U W Z : Finset (Face F)}
open Moments.Reduce Moments.Flip Moments.Collapse Moments.Present
variable {L R P : Arm (Fin n)}

/-- The triangle in the current disk lies on the left. The other
side is cut if the edge is eligible or has no opposite triangle. -/
def CutSide (p : Sites n) (b : Table n) (F : Finset (Set (Fin n))) (i j : Fin n) : Prop :=
  Eligible p b i j ∨ ∀ B : Face F, ¬ OnLeft p B.val j i

theorem Free.cut (d : Free p b A i j) (hb : IsBottleneck p b) (h : OnLeft p A.val i j) :
    CutSide p b F i j := by
  by_cases e : Eligible p b i j
  · exact .inl e
  exact .inr (fun B v => d B ⟨h,v,e,fun r => e (r.reverse hb)⟩)

theorem Across.sewn (e : Across p b A i j B) : ¬ CutSide p b F i j :=
  fun d => d.elim e.2.2.1 (fun w => w B e.2.1)

/-- Terminal arms occur exactly at cut sides. The root's own closing
side is tested separately, in its positive boundary direction. -/
def MatchesSide (p : Sites n) (b : Table n) (F : Finset (Set (Fin n)))
    (P : Arm (Fin n)) (i j : Fin n) := P = .side ↔ CutSide p b F i j

def Stitched (p : Sites n) (b : Table n) (F : Finset (Set (Fin n))) :
    Arm (Fin n) → Fin n → Fin n → Prop
  | .side,_,_ => True
  | .fork L k R,i,j => MatchesSide p b F L i k ∧ Stitched p b F L i k ∧
      MatchesSide p b F R k j ∧ Stitched p b F R k j

def sites (A : Face F) : Finset (Fin n) := A.val.toFinset

theorem sites_injective (F : Finset (Set (Fin n))) :
    Function.Injective (sites (F:=F)) :=
  fun _ _ h => Subtype.ext (Set.toFinset_inj.mp h)

structure Built (p : Sites n) (b : Table n) (U : Finset (Face F))
    (P : Arm (Fin n)) (i j : Fin n) : Prop where
  positive : All (fun x y z => 0 < Moments.area (p x) (p y) (p z)) P i j
  seams : Stitched p b F P i j
  faces : panels P i j = U.image sites
  count : P.size = U.card

theorem empty_arm (p : Sites n) (b : Table n) (F : Finset (Set (Fin n))) (i j : Fin n) :
    Built p b (∅ : Finset (Face F)) .side i j :=
  ⟨trivial,trivial,by simp [panels],by simp [Arm.size]⟩

theorem Rooted.assemble (t : Rooted p b U A i j) (hb : IsBottleneck p b)
    (u : Triangulates p F) (ac : (retained p b F).IsAcyclic) :
    ∃ P, Built p b U P i j := by
  induction U using Finset.strongInductionOn generalizing A i j with
  | _ U ih =>
    obtain ⟨k,s,pos⟩ := t.apex
    have make (x y : Fin n) (d : ¬ (x = j ∧ y = i)) (h : OnLeft p A.val x y) :
        ∃ P, Built p b (slot p b U A x y) P x y ∧ MatchesSide p b F P x y := by
      by_cases cross : ∃ B, Across p b A x y B
      · obtain ⟨B,e⟩ := cross
        have child := t.child u ac e d
        obtain ⟨P,v⟩ := ih _ (branch_smaller t.piece.root _ B) child
        have nonempty := Finset.card_pos.mpr (show (branch (retained p b F) U A B).Nonempty from ⟨B,child.piece.root⟩)
        have big : P ≠ .side := by
          rintro rfl
          rw [← v.count,Arm.size] at nonempty
          exact lt_irrefl _ nonempty
        rw [slot_branch u e]
        exact ⟨P,v,iff_of_false big e.sewn⟩
      have free : Free p b A x y := fun B v => cross ⟨B,v⟩
      rw [slot_empty free]
      exact ⟨.side,empty_arm _ _ _ _ _,iff_of_true rfl (free.cut hb h)⟩
    have ne := t.base.ends.2.2
    have left : OnLeft p A.val i k := ⟨j,s,pos⟩
    have right : OnLeft p A.val k j := by
      rw [s]
      exact (show Turn k j i k j from Or.inr (Or.inl ⟨rfl,rfl⟩)).left pos
    obtain ⟨L,l,cl⟩ := make i k (fun e => ne e.1.symm) left
    obtain ⟨R,r,cr⟩ := make k j (fun e => ne e.2) right
    refine ⟨.fork L k R,⟨⟨pos,l.positive,r.positive⟩,
      ⟨cl,l.seams,cr,r.seams⟩,?_,?_⟩⟩
    · have label : sites A = {i,k,j} := by simp [sites,s]
      rw [panels,l.faces,r.faces]
      have eq := congrArg (fun W : Finset (Face F) => W.image sites) (t.partition u s pos)
      simp only [image_insert,image_union,label] at eq
      exact eq.symm
    rw [Arm.size,l.count,r.count]
    exact (t.count u ac s pos).symm

end UltrametricPotentials.Assembly
