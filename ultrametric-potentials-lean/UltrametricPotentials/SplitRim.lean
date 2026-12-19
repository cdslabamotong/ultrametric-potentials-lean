import InsertVisible
/-! Boundary arcs of a diagonal, numbered from each end in cyclic order. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j k l m r a b : ℕ} {M : Model n} {H : Pattern n} {p : Config}
  {A B C : Arm (Fin (n+1))} {L R : Faces} {I J : Finset ℕ}

/-- On the valid interval 0 ≤ k ≤ n, at most one wrap is necessary. -/
def around (n a k : ℕ) := if a+k ≤ n then a+k else a+k-(n+1)
def visit (n a k : ℕ) := index n (around n a k)

theorem around_bound (ha : a ≤ n) (hk : k ≤ n) : around n a k ≤ n := by
  unfold around
  split <;> omega

theorem visit_val (ha : a ≤ n) (hk : k ≤ n) :
    (visit n a k).val = around n a k := min_eq_left (around_bound ha hk)

theorem visit_zero (ha : a ≤ n) : visit n a 0 = index n a := by
  simp [visit,around,ha]

theorem visit_inj (ha : a ≤ n) (hk : k ≤ n) (hl : l ≤ n)
    (e : visit n a k = visit n a l) : k = l := by
  have t := congrArg Fin.val e
  rw [visit_val ha hk,visit_val ha hl] at t
  unfold around at t
  split_ifs at t <;> omega

theorem visit_left (ij : i < j) (jn : j ≤ n) :
    visit n i (j-i) = index n j := by
  simp [visit,around,Nat.add_sub_of_le ij.le,jn]

theorem visit_right (ij : i < j) (jn : j ≤ n) :
    visit n j (n+1-(j-i)) = index n i := by
  unfold visit around
  congr 1
  split <;> omega

theorem word_join (n a b c : ℕ) :
    Reduce.sequence (index n) a b ++ Reduce.sequence (index n) (a+b) c =
      Reduce.sequence (index n) a (b+c) := by
  simp only [Reduce.sequence,← List.map_append]
  rw [← List.range'_append,one_mul]

theorem word_forward (ij : i < j) (jn : j ≤ n) :
    Reduce.sequence (visit n i) 0 (j-i) = Reduce.sequence (index n) i (j-i) := by
  apply List.ext_getElem (by simp [Reduce.sequence])
  intro k h _
  simp only [Reduce.sequence,List.length_map,List.length_range'] at h
  simp only [Reduce.sequence,List.getElem_map,List.getElem_range',one_mul,zero_add,
    visit,around,if_pos (by omega : i+k ≤ n)]

theorem word_return (ij : i < j) (jn : j ≤ n) :
    Reduce.sequence (visit n j) 0 (n+1-(j-i)) =
      Reduce.sequence (index n) j (n+1-j) ++ Reduce.sequence (index n) 0 i := by
  apply List.ext_getElem (by simp [Reduce.sequence]; omega)
  intro k h _
  by_cases e : k < n+1-j
  · rw [List.getElem_append_left (by simpa [Reduce.sequence] using e)]
    simp only [Reduce.sequence,List.getElem_map,List.getElem_range',one_mul,zero_add,
      visit,around,if_pos (by omega : j+k ≤ n)]
  rw [List.getElem_append_right (by simp [Reduce.sequence]; omega)]
  simp only [Reduce.sequence,List.getElem_map,List.getElem_range',one_mul,zero_add,
    List.length_map,List.length_range',visit,around,if_neg (by omega : ¬ j+k ≤ n)]
  congr 1
  omega

theorem arc_rotation (ij : i < j) (jn : j ≤ n) :
    List.IsRotated (Reduce.sequence (index n) 0 (n+1))
      (Reduce.sequence (visit n i) 0 (j-i) ++
       Reduce.sequence (visit n j) 0 (n+1-(j-i))) := by
  rw [word_forward ij jn,word_return ij jn,← List.append_assoc]
  have first := word_join n i (j-i) (n+1-j)
  rw [show i+(j-i)=j by omega, show j-i+(n+1-j)=n+1-i by omega] at first
  have last := word_join n 0 i (n+1-i)
  rw [zero_add,show i+(n+1-i)=n+1 by omega] at last
  rw [first,← last]
  exact List.isRotated_append

/-- The second endpoint occurs only once in the rotated word. -/
theorem split_at_unique {α : Type} {x : α} {u v w z : List α}
    (nd : (u ++ x :: v).Nodup) (e : u ++ x :: v = w ++ x :: z) :
    u = w ∧ v = z := by
  have g : (u ++ x :: v)[w.length]? = some x := by
    rw [e,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have h : (u ++ x :: v)[u.length]? = some x := by
    rw [List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have wu : w.length < (u ++ x :: v).length := by rw [e]; simp
  rw [List.getElem?_eq_getElem wu] at g
  rw [List.getElem?_eq_getElem (by simp)] at h
  have eq := nd.getElem_inj_iff.mp (Option.some.inj (h.trans g.symm))
  obtain ⟨l,r⟩ := List.append_inj e eq
  exact ⟨l,(List.cons.inj r).2⟩

end UltrametricPotentials.Moments.Flip
