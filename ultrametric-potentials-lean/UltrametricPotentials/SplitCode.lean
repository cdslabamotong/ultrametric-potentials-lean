import SplitRim
/-! Expose the given edge without a flip and produce two positive numbered polygons. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j k l m r a b : ℕ} {M : Model n} {H : Pattern n} {p : Config}
  {A B C : Arm (Fin (n+1))} {L R : Faces} {I J : Finset ℕ}

/-- A nonconsecutive edge with an interior vertex on each boundary arc. -/
structure InnerEdge (H : Pattern n) (i j : ℕ) : Prop where
  edge : Link H.faces i j
  gap : i+1 < j
  bound : j ≤ n
  off : 0 < i ∨ j < n

theorem InnerEdge.expose (e : InnerEdge H i j) (pos : StrictFaces H.faces p)
    (c : Code (index n) 0 n H.faces C) :
    ∃ A B, Recut (outer (index n) n C) ⟨index n i,index n j,A,B⟩ := by
  obtain ⟨m,im,mj,h⟩ := link_face H.split e.edge e.gap
  have z := (strict_index H p).mpr pos i m j im mj h
  obtain ⟨D,E,F,r⟩ := (center_face (code_face c h) (outer_positive c pos) z).turn.turn
  exact ⟨_,_,r.trans (.swap _)⟩

theorem word_head (ha : a ≤ n) (t : ℕ) :
    Reduce.sequence (visit n a) 0 (t+1) =
      index n a :: Reduce.sequence (visit n a) 1 t := by
  rw [Reduce.sequence,List.range'_succ,List.map_cons,visit_zero ha]
  rfl

theorem cut_words (e : InnerEdge H i j) (c : Code (index n) 0 n H.faces C)
    (r : Recut (outer (index n) n C) ⟨index n i,index n j,A,B⟩) :
    A.inside = Reduce.sequence (visit n i) 1 (j-i-1) ∧
    B.inside = Reduce.sequence (visit n j) 1 (n+1-(j-i)-1) := by
  have ij := e.edge.1
  have jn := e.bound
  have g := (r.steps (0,0) (0,0) (fun _ => (0,0))).rim
  rw [code_rim c] at g
  have h := g.symm.trans (arc_rotation ij jn)
  have u := word_head (ij.le.trans jn) (j-i-1)
  have v := word_head jn (n+1-(j-i)-1)
  rw [show j-i-1+1=j-i by omega] at u
  rw [show n+1-(j-i)-1+1=n+1-(j-i) by omega] at v
  rw [u,v] at h
  have nd := r.simple (code_simple c (fun _ x _ y => index_inj x y))
  simp only [Disk.rim,List.cons_append] at nd h
  have eq := same_start nd h
  exact split_at_unique (List.nodup_cons.mp nd).2 eq

/-- The base is directed from local zero to local m. The closing
boundary side goes in the reverse direction. -/
structure Piece (n : ℕ) (p : Config) (a b : ℕ) (T : Pattern m) (D : Arm (Fin (n+1))) :
    Prop where
  start : a ≤ n
  stop : b ≤ n
  smaller : m < n
  last : visit n a m = index n b
  code : Code (visit n a) 0 m T.faces D
  positive : StrictFaces T.faces (place p ∘ visit n a)

theorem make_piece (ha : a ≤ n) (hb : b ≤ n) (sm : m < n) (sz : 2 ≤ m)
    (last : visit n a m = index n b)
    (w : A.inside = Reduce.sequence (visit n a) 1 (m-1))
    (o : All (fun x y z => 0 < area (place p x) (place p y) (place p z)) A
      (index n a) (index n b)) :
    ∃ T : Pattern m, Piece n p a b T A := by
  have len : A.size = m-1 := by
    simpa only [inside_length,Reduce.sequence,List.length_map,List.length_range'] using
      congrArg List.length w
  rw [← len] at w
  obtain ⟨F,c⟩ := code_inside (l:=0) (ι:=visit n a) w
  rw [show 0+A.size+1=m by omega] at c
  refine ⟨⟨F,sz,c.split⟩,ha,hb,sm,last,c,c.strict ?_⟩
  rw [visit_zero ha,last]
  exact o

/-- Retain the precise change of cut for later restriction and pasting. -/
structure Decomposition (H : Pattern n) (p : Config) (i j : ℕ)
    (P : Pattern (j-i)) (Q : Pattern (n+1-(j-i))) : Prop where
  inner : InnerEdge H i j
  cut : ∃ C A B, Code (index n) 0 n H.faces C ∧
    Recut (outer (index n) n C) ⟨index n i,index n j,A,B⟩ ∧
    Piece n p i j P A ∧ Piece n p j i Q B

theorem split_edge (e : InnerEdge H i j) (pos : StrictFaces H.faces p) :
    ∃ (P : Pattern (j-i)) (Q : Pattern (n+1-(j-i))), Decomposition H p i j P Q := by
  obtain ⟨C,c⟩ := encode (index n) H.split
  obtain ⟨A,B,r⟩ := e.expose pos c
  have o := r.pos (outer_positive c pos)
  obtain ⟨x,y⟩ := cut_words e c r
  obtain ⟨⟨ij,_⟩,gap,jn,off⟩ := e
  have hi := ij.le.trans jn
  obtain ⟨P,l⟩ := make_piece (p:=p) hi jn (by omega) (by omega) (visit_left ij jn) x o.1
  obtain ⟨Q,v⟩ := make_piece (p:=p) jn hi (by omega) (by omega) (visit_right ij jn) y o.2
  exact ⟨P,Q,⟨⟨ij,by assumption⟩,gap,jn,off⟩,C,A,B,c,r,l,v⟩

end UltrametricPotentials.Moments.Flip
