import InsertVisible

/-! Lemma 5.2.4, exposing the universal quantifier over reachable
minimizers. The proof follows the descent step of insert_clear. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j : ℕ} {M : Model n} {A : Arm (Fin (n+1))} {S : Disk (Fin (n+1))}

theorem every_minimum_contains (ij : i < j) (jn : j ≤ n)
    (visible : VisibleDiagonal M.dev M.marks M.mark n i j)
    (old : Code (index n) 0 n M.pattern.faces A)
    (r : Steps (M.p i) (M.p j) (place M.p) (outer (index n) n A) S)
    (best : ∀ T, Steps (M.p i) (M.p j) (place M.p) (outer (index n) n A) T →
      phi (height (M.p i) (M.p j)) (place M.p) S ≤
      phi (height (M.p i) (M.p j)) (place M.p) T) :
    ∃ (H : Pattern n) (B : Arm (Fin (n+1))), Code (index n) 0 n H.faces B ∧
      Recut S (outer (index n) n B) ∧ Insertion M i j H := by
  obtain ⟨H,B,new,q⟩ := restore_code old (fun _ x _ y => index_inj x y) r
  have steps := r.trans (q.steps _ _ _)
  have pos := steps.strict_faces old new M.pos
  have same := steps.table old new
  refine ⟨H,B,new,q,pos,?_,same,A,B,old,new,steps⟩
  by_contra absent
  let N := Model.mk H M.p pos
  have clear : Clear M.marks (M.mark i) (M.mark j) :=
    fun z hz bt => visible.2 z bt (.inl hz)
  have fresh := clear_transfer (M:=M) (N:=N) (ij.le.trans jn) jn same clear
  have missing := missing_of_clear (M:=N) ij jn fresh absent
  obtain ⟨T,next,drop,_⟩ := task_B_disk.{0} missing new
  exact (not_lt_of_ge (best T (steps.trans next))) (drop.trans_eq (q.cost _ _))

end UltrametricPotentials.Moments.Flip
