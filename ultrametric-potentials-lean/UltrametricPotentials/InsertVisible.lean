import FlipVisibility
/-! At a minimum reachable by improving flips and changes of cut,
every specified clear chord for the objective is a triangulation edge. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j a b c d : ℕ} {M : Model n} {s t u : ℝ} {U V : Set M.Space}
variable {A B : Arm (Fin (n+1))} {S T : Disk (Fin (n+1))} {K H : Pattern n} {q : Config}

/-- This certificate records the original and terminal triangulations
using the same numbered corners, with a route between the two codes. -/
structure Insertion (M : Model n) (i j : ℕ) (H : Pattern n) : Prop where
  positive : StrictFaces H.faces M.p
  edge : Link H.faces i j
  same : SameTable n (cornerDist M.pattern.faces n M.p) (cornerDist H.faces n M.p)
  route : ∃ A B, Code (index n) 0 n M.pattern.faces A ∧ Code (index n) 0 n H.faces B ∧
    Steps (M.p i) (M.p j) (place M.p) (outer (index n) n A) (outer (index n) n B)

theorem insert_clear (ij : i < j) (jn : j ≤ n) (clear : Clear M.marks (M.mark i) (M.mark j)) :
    ∃ H : Pattern n, Insertion M i j H := by
  obtain ⟨A,old⟩ := encode (index n) M.pattern.split
  obtain ⟨S,r,best⟩ := reachable_minimum (M.p i) (M.p j) (place M.p) (outer (index n) n A)
  obtain ⟨H,B,new,q⟩ := restore_code old (fun _ x _ y => index_inj x y) r
  have steps := r.trans (q.steps _ _ _)
  have pos := steps.strict_faces old new M.pos
  have same := steps.table old new
  refine ⟨H,pos,?_,same,A,B,old,new,steps⟩
  by_contra absent
  let N := Model.mk H M.p pos
  have fresh := clear_transfer (M:=M) (N:=N) (ij.le.trans jn) jn same clear
  have missing := missing_of_clear (M:=N) ij jn fresh absent
  obtain ⟨T,next,drop,_⟩ := task_B_disk.{0} missing new
  have upper := best T (steps.trans next)
  exact (not_lt_of_ge upper) (drop.trans_eq (q.cost _ _))

/-- Diagonal insertion on an arbitrary positive presentation, including
presentations with overlapping developments. -/
theorem insert_visible (ij : i < j) (jn : j ≤ n)
    (visible : VisibleDiagonal M.dev M.marks M.mark n i j) :
    ∃ H : Pattern n, Insertion M i j H :=
  insert_clear (M:=M) ij jn (fun z hz bt => visible.2 z bt (.inl hz))

/-- Insertion preserves feasibility for every boundary trace predicate.
The map on the quotient itself can change. -/
theorem Insertion.traces {Y : Type*} [MetricSpace Y] (g : Insertion M i j H)
    (k : ℝ) (Q : Rule (Fin (n+1)) Y) :
    (∃ F, ChartMap (index n) (place M.p ∘ index n) n k Q M.pattern.faces F) ↔
    (∃ F, ChartMap (index n) (place M.p ∘ index n) n k Q H.faces F) := by
  obtain ⟨A,B,old,new,r⟩ := g.route
  rw [← outer_iff old,← outer_iff new]
  exact r.preserve

/-- In the positive branch of compact selection there is an actual
triangulation edge realizing an active nonboundary pair. -/
theorem selected_insertion {z : Presentation n} {b cap w : Moments.Table}
    (winner : Winner b cap w z) (pos : StrictFaces z.1.faces z.2)
    (size : 3 ≤ n) (weights : PositiveWeights n w) (ultra : UltraBounds n b) :
    let M := Model.mk z.1 z.2 pos
    ∃ i j H, i+1 < j ∧ j ≤ n ∧ (0 < i ∨ j < n) ∧ Insertion M i j H ∧
      cornerDist H.faces n z.2 i j = b i j ∧ length (z.2 i) (z.2 j) = b i j := by
  let M := Model.mk z.1 z.2 pos
  obtain ⟨i,j,gap,jn,off,tight,v⟩ := winner.visible M.indexed M.matching
    (fun _ hi => M.dev_mark hi) size weights ultra
  have hi : i ≤ n := by omega
  obtain ⟨H,g⟩ := insert_visible (M:=M) (by omega : i < j) jn v
  refine ⟨i,j,H,gap,jn,off,g,?_,?_⟩
  · exact (g.same i hi j jn).symm.trans ((M.dist_mark hi jn).symm.trans tight)
  have straight := v.1
  change Straight M.dev (M.mark i) (M.mark j) at straight
  rw [Straight,M.dev_mark hi,M.dev_mark jn] at straight
  change length (M.p i) (M.p j) = _
  rw [length,straight,Real.sqrt_sq dist_nonneg,tight]

end UltrametricPotentials.Moments.Flip

