import PatchMetric
/-! The rim lists the corner occurrences with their multiplicities.
A change of cut and a legal flip preserve its cyclic order. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Reduce
open Intrinsic Perturb Vary
open scoped Classical
variable {α : Type} {Y : Type*} [MetricSpace Y] {p : α → Plane} {a b c d : α}
  {k t : ℝ} {f g : Plane → Y}

open Collapse Present Finset
variable {n i j l r m : ℕ} {K H : Faces} {I J : Finset ℕ} {x y : Node}
  {A B : Arm α} {ι : ℕ → α} {q : Config} {Q : Rule α Y} {F G : Node → Y}

def Arm.inside : Arm α → List α
  | .side => []
  | .fork L c R => L.inside ++ c :: R.inside

def Disk.rim (S : Disk α) := (S.a :: S.left.inside) ++ (S.b :: S.right.inside)

theorem inside_length (A : Arm α) : A.inside.length = A.size := by
  induction A with
  | side => rfl
  | fork l c r h g =>
    simp only [Arm.inside,List.length_append,List.length_cons,h,g,Arm.size]
    omega

theorem rim_length (S : Disk α) : S.rim.length = S.size + 2 := by
  simp only [Disk.rim,List.length_append,List.length_cons,inside_length,Disk.size]
  omega

theorem Route.rim {S T : Disk α} (h : Route p S T) : List.IsRotated S.rim T.rim := by
  induction h with
  | stay => exact List.IsRotated.refl _
  | swap => exact List.isRotated_append
  | @turn a b c A B C =>
    simpa only [focus,Disk.rim,Arm.inside,List.append_assoc,List.cons_append] using
      (List.isRotated_append (l:=a :: A.inside) (l':=(b :: B.inside) ++ (c :: C.inside)))
  | @replace a b c d L R B C _ _ _ _ =>
    simpa only [focus,Disk.rim,Arm.inside,List.append_assoc,List.cons_append] using
      (List.isRotated_append (l:=a :: L.inside)
        (l':=(d :: R.inside) ++ (b :: B.inside) ++ (c :: C.inside)))
  | trans _ _ l r => exact l.trans r

def sequence (ι : ℕ → α) (l n : ℕ) := (List.range' l n).map ι

theorem sequence_cut (ι : ℕ → α) (s u v : ℕ) : sequence ι s (u+v+1) =
    sequence ι s u ++ ι (s+u) :: sequence ι (s+u+1) v := by
  rw [show u+v+1 = u+(v+1) by omega]
  simp only [sequence,← List.range'_append,one_mul,List.map_append,List.range'_succ,List.map_cons]

theorem inside_code (h : Code ι l r K A) : A.inside = sequence ι (l+1) A.size := by
  induction h with
  | side => rfl
  | @cut l m r K H A B lm mr L _ x y =>
    have eq := L.size
    rw [Arm.inside,Arm.size,sequence_cut,show l+1+A.size=m by omega,x,y]

theorem code_inside (h : A.inside = sequence ι (l+1) A.size) :
    ∃ K, Code ι l (l + A.size + 1) K A := by
  induction A generalizing l with
  | side => exact ⟨_,.side _⟩
  | fork L d R x y =>
    rw [Arm.inside,Arm.size,sequence_cut] at h
    obtain ⟨a,b⟩ := List.append_inj h (by simp [inside_length,sequence])
    obtain ⟨rfl,t⟩ := List.cons.inj b
    obtain ⟨K,u⟩ := x a
    obtain ⟨H,v⟩ := y t
    rw [show l+1+L.size = l+L.size+1 by omega] at v ⊢
    rw [Arm.size,show l+(L.size+R.size+1)+1 = l+L.size+1+R.size+1 by omega]
    exact ⟨_,.cut (by omega) (by omega) u v⟩

theorem read_word (x : α) (w : List α) :
    sequence (fun i => w.getD i x) 0 w.length = w := by
  apply List.ext_getElem (by simp [sequence])
  intro i h k
  simp only [sequence,List.getElem_map,List.getElem_range',one_mul,zero_add,
    List.getD_eq_getElem?_getD,List.getElem?_eq_getElem k,Option.getD_some]

theorem arm_numbering (a b : α) (A : Arm α) :
    ∃ (ι : ℕ → α) (K : Faces), Code ι 0 (A.size+1) K A ∧ ι 0 = a ∧ ι (A.size+1) = b := by
  let w := a :: (A.inside ++ [b])
  let u := fun i => w.getD i a
  have h : sequence u 0 (A.size+1+1) = a :: (A.inside ++ [b]) := by
    rw [show A.size+1+1 = w.length by simp [w,inside_length]]
    exact read_word a w
  have eq : sequence u 0 (A.size+1+1) = u 0 :: (sequence u 1 A.size ++ [u (A.size+1)]) := by
    unfold sequence
    rw [List.range'_succ,List.range'_concat]
    simp [Nat.add_comm]
  rw [eq] at h
  obtain ⟨x,t⟩ := List.cons.inj h
  obtain ⟨y,z⟩ := List.append_inj t (by simp [inside_length,sequence])
  obtain ⟨K,m⟩ := code_inside (l:=0) (ι:=u) y.symm
  rw [Nat.zero_add] at m
  exact ⟨u,K,m,x,(List.cons.inj z).1⟩

end UltrametricPotentials.Moments.Reduce
