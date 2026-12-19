import SplitFaces
/-! Directed boundary sides, local placements and arbitrary markings on the two pieces. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j k l m r a b : ℕ} {M : Model n} {H : Pattern n} {p : Config}
  {A B C : Arm (Fin (n+1))} {L R : Faces} {I J : Finset ℕ}

variable {T : Pattern m} {P : Pattern (j-i)} {Q : Pattern (n+1-(j-i))}
variable {α : Type*}

/-- List the m consecutive sides before closing the polygon. -/
def chainSides (f : ℕ → α) (m : ℕ) := (List.range' 0 m).map fun k => (f k,f (k+1))
def perimeter (f : ℕ → α) (m : ℕ) := chainSides f m ++ [(f m,f 0)]
def outgoing (n : ℕ) (x : Fin (n+1)) :=
  (x,index n (if x.val < n then x.val+1 else 0))

theorem visit_step (ha : a ≤ n) (hk : k < n) :
    outgoing n (visit n a k) = (visit n a k,visit n a (k+1)) := by
  unfold outgoing
  rw [visit_val ha hk.le]
  apply congrArg (Prod.mk (visit n a k))
  change index n _ = index n (around n a (k+1))
  congr 1
  unfold around
  split_ifs <;> omega

theorem chain_map (ha : a ≤ n) (hm : m ≤ n) :
    (Reduce.sequence (visit n a) 0 m).map (outgoing n) = chainSides (visit n a) m := by
  rw [Reduce.sequence,List.map_map,chainSides]
  apply List.map_congr_left
  intro k hk
  simp only [List.mem_range',one_mul,zero_add] at hk
  obtain ⟨_,u,rfl⟩ := hk
  exact visit_step ha (lt_of_lt_of_le u hm)

theorem perimeter_map (n : ℕ) :
    (Reduce.sequence (index n) 0 (n+1)).map (outgoing n) = perimeter (index n) n := by
  rw [Reduce.sequence,List.range'_concat,List.map_append,List.map_append,perimeter]
  congr 1
  · rw [List.map_map,chainSides]
    apply List.map_congr_left
    intro k hk
    simp only [List.mem_range',one_mul,zero_add] at hk
    obtain ⟨_,u,rfl⟩ := hk
    simp [Function.comp,outgoing,index,u,min_eq_left u.le]
  simp [outgoing,index]

theorem Piece.numbering (s : Piece n p a b T A) :
    (∀ k ≤ m, ∀ l ≤ m, visit n a k = visit n a l → k = l) ∧
    visit n a 0 = index n a ∧ visit n a m = index n b ∧
    (∀ k ≤ m, (place p ∘ visit n a) k = p (around n a k)) := by
  refine ⟨fun _ hk _ hl => visit_inj s.start (hk.trans s.smaller.le) (hl.trans s.smaller.le),
    visit_zero s.start,s.last,?_⟩
  intro k hk
  exact at_index (around_bound s.start (hk.trans s.smaller.le)) p

/-- Local realizations use the old placement, including the closing edge. -/
def Piece.model (s : Piece n p a b T A) : Model m :=
  ⟨T,place p ∘ visit n a,s.positive⟩

theorem Piece.endpoints (s : Piece n p a b T A) :
    s.model.p 0 = p a ∧ s.model.p m = p b := by
  change place p (visit n a 0) = p a ∧ place p (visit n a m) = p b
  rw [visit_zero s.start,s.last,at_index s.start,at_index s.stop]
  exact ⟨rfl,rfl⟩

/-- An arbitrary original labeling, possibly many-to-one, is pulled back
along the two occurrence numberings. -/
theorem Piece.closing (s : Piece n p a b T A) (f : Fin (n+1) → α) :
    perimeter (f ∘ visit n a) m =
      chainSides (f ∘ visit n a) m ++ [(f (index n b),f (index n a))] := by
  rw [perimeter,Function.comp_apply,Function.comp_apply,visit_zero s.start,s.last]

theorem relabel_sides (g : ℕ → Fin (n+1)) (m : ℕ) (f : Fin (n+1) → α) :
    (chainSides g m).map (Prod.map f f) = chainSides (f ∘ g) m := by
  rw [chainSides,List.map_map]
  rfl

/-- Every original directed boundary side occurs in cyclic order with
its multiplicity. Applying this with id retains the full occurrence data. -/
theorem Decomposition.boundary (d : Decomposition H p i j P Q) (f : Fin (n+1) → α) :
    List.IsRotated (perimeter (f ∘ index n) n)
      (chainSides (f ∘ visit n i) (j-i) ++ chainSides (f ∘ visit n j) (n+1-(j-i))) := by
  obtain ⟨_,_,_,_,_,l,r⟩ := d.cut
  have t := (arc_rotation d.inner.edge.1 d.inner.bound).map (outgoing n)
  rw [perimeter_map,List.map_append,chain_map l.start l.smaller.le,
    chain_map r.start r.smaller.le] at t
  have z := t.map (Prod.map f f)
  rw [perimeter,List.map_append,List.map_append,relabel_sides,relabel_sides,relabel_sides] at z
  exact z

theorem Decomposition.closing (d : Decomposition H p i j P Q) (f : Fin (n+1) → α) :
    perimeter (f ∘ visit n i) (j-i) =
      chainSides (f ∘ visit n i) (j-i) ++ [(f (index n j),f (index n i))] ∧
    perimeter (f ∘ visit n j) (n+1-(j-i)) =
      chainSides (f ∘ visit n j) (n+1-(j-i)) ++ [(f (index n i),f (index n j))] := by
  obtain ⟨_,_,_,_,_,l,r⟩ := d.cut
  exact ⟨l.closing f,r.closing f⟩

end UltrametricPotentials.Moments.Flip
