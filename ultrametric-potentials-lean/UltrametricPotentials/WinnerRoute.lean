import GoodFamily

/-!
# Restoring a positive disk after reducing flat faces

The route of Section 5.1 preserves the cyclic list of corner occurrences.
Recutting at occurrence zero restores the original linear order, using
occurrence indices even when several of their labels agree. Short maps
to each disk's intrinsic quotient give both metric comparisons.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset Filter Topology
open scoped Classical

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {X : Model n}
  {w cap : Moments.Table} {z : Presentation n}

variable {A B : Arm (Fin (n+1))} {S : Disk (Fin (n+1))} {H : Pattern n}

theorem Recut.toRoute {α : Type} {U V : Disk α} (r : Recut U V) (p : α → Plane) :
    Route p U V := by
  induction r with
  | stay => exact .stay _
  | swap => exact .swap _
  | turn => exact .turn ..
  | trans _ _ l r => exact l.trans r

/-- A terminal positive disk can be numbered with the original occurrences. -/
theorem restore_reduced (old : Code (index n) 0 n T.faces A)
    (r : Route (place p) (outer (index n) n A) S) (pos : Positive (place p) S) :
    ∃ (H : Pattern n) (B : Arm (Fin (n+1))), Code (index n) 0 n H.faces B ∧ StrictFaces H.faces p ∧
      Route (place p) (outer (index n) n A) (outer (index n) n B) := by
  have mem : index n 0 ∈ S.rim := r.rim.mem_iff.mp (by simp [outer, Disk.rim])
  obtain ⟨y,B,cut⟩ := restore_start mem
  have path := r.trans (cut.toRoute _)
  have nd := code_simple old (fun _ x _ y => index_inj x y)
  have rot := path.rim
  simp only [outer,Disk.rim,Arm.inside,List.cons_append] at nd rot
  have eq := same_start nd rot
  have size : B.size = A.size := by
    simpa [outer,Disk.size,Arm.size] using path.size
  obtain ⟨inside,last⟩ := List.append_inj eq (by rw [inside_length,inside_length,size])
  have ey := (List.cons.inj last).1
  subst y
  rw [inside_code old,← size] at inside
  obtain ⟨F,new⟩ := code_inside (l:=0) (ι:=index n) inside.symm
  rw [size,old.size] at new
  let H : Pattern n := ⟨F,T.size,new.split⟩
  exact ⟨H,B,new,(strict_index H p).mp (new.strict (cut.pos pos).1),path⟩

theorem reduced_same_table (old : Code (index n) 0 n T.faces A)
    (new : Code (index n) 0 n H.faces B)
    (path : Route (place p) (outer (index n) n A) (outer (index n) n B)) :
    SameTable n (cornerDist T.faces n p) (cornerDist H.faces n p) := by
  intro a ha b hb
  have l := route_bound new (.stay _) (path.preserve.mp (reference_map T p old))
    (index n a) (index n b)
  have u := route_bound old (.stay _) (path.preserve.mpr (reference_map H p new))
    (index n a) (index n b)
  rw [ref_dist] at l u
  simp only [index,min_eq_left ha,min_eq_left hb] at l u
  exact le_antisymm l u

/-- Keep the actual placement. Both the primary and secondary comparisons
in Winner hold against every competitor after the route. -/
theorem reduced_winner {b : Moments.Table} (winner : Winner b cap w (T,p))
    (old : Code (index n) 0 n T.faces A) (new : Code (index n) 0 n H.faces B)
    (path : Route (place p) (outer (index n) n A) (outer (index n) n B))
    (pos : StrictFaces H.faces p) :
    Winner b cap w (H,p) := by
  have same := reduced_same_table old new path
  exact ⟨⟨winner.normal, fun i j k ij jk m => (pos i j k ij jk m).le,
    same.transfer winner.bounds⟩, winner.2.transfer H.size same⟩

end UltrametricPotentials.Moments.Flip
