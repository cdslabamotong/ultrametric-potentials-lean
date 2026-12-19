import SplitSeam
/-! Draft 6, Section 5.2. The division can be applied directly to the pattern produced by insertion. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j k l m r a b : ℕ} {M : Model n} {H : Pattern n} {p : Config}
  {A B C : Arm (Fin (n+1))} {L R : Faces} {I J : Finset ℕ}

/-- n is the last index. Hence the original polygon has n+1 occurrences.
The two local closing sides go from j to i and from i to j, respectively. -/
structure Division (M : Model n) (i j : ℕ) where
  inner : InnerEdge M.pattern i j
  first : Pattern (j-i)
  second : Pattern (n+1-(j-i))
  original : Arm (Fin (n+1))
  forward : Arm (Fin (n+1))
  back : Arm (Fin (n+1))
  code : Code (index n) 0 n M.pattern.faces original
  cut : Recut (outer (index n) n original) ⟨index n i,index n j,forward,back⟩
  left : Part M i j first forward
  right : Part M j i second back

namespace Division
variable (d : Division M i j)

theorem decomposition : Decomposition M.pattern M.p i j d.first d.second :=
  ⟨d.inner,d.original,d.forward,d.back,d.code,d.cut,d.left.toPiece,d.right.toPiece⟩

include d in
theorem counts :
    (3 ≤ j-i+1 ∧ j-i+1 < n+1) ∧ (3 ≤ n+1-(j-i)+1 ∧ n+1-(j-i)+1 < n+1) ∧
    (j-i+1)+(n+1-(j-i)+1) = (n+1)+2 := by
  have u := d.first.size
  have v := d.second.size
  have x := d.left.smaller
  have y := d.right.smaller
  omega

theorem partition :
    onArc n i d.first.faces ∪ onArc n j d.second.faces = M.pattern.faces ∧
    Disjoint (onArc n i d.first.faces) (onArc n j d.second.faces) :=
  ⟨d.decomposition.cover,d.decomposition.disjoint⟩

theorem regions :
    IsClosed (Set.range d.left.embed) ∧ IsClosed (Set.range d.right.embed) ∧
    Set.range d.left.embed ∪ Set.range d.right.embed = Set.univ ∧
    Set.range d.left.embed ∩ Set.range d.right.embed = M.tile {i,j} := by
  rw [d.left.range,d.right.range]
  exact ⟨d.left.closed,d.right.closed,d.decomposition.regions (M:=M),
    d.decomposition.intersection (M:=M)⟩

theorem seam (x : d.left.child.Space) (y : d.right.child.Space) :
    d.left.embed x = d.right.embed y ↔ ∃ t ∈ Set.Icc (0:ℝ) 1,
      x = d.left.child.put (edgePoint 0 (j-i) t) ∧
      y = d.right.child.put (edgePoint 0 (n+1-(j-i)) (1-t)) :=
  d.decomposition.seam_iff d.left d.right x y

include d in
theorem sides {α : Type*} (f : Fin (n+1) → α) :
    let a := chainSides (f ∘ visit n i) (j-i)
    let b := chainSides (f ∘ visit n j) (n+1-(j-i))
    List.IsRotated (perimeter (f ∘ index n) n) (a ++ b) ∧
    perimeter (f ∘ visit n i) (j-i) = a ++ [(f (index n j),f (index n i))] ∧
    perimeter (f ∘ visit n j) (n+1-(j-i)) = b ++ [(f (index n i),f (index n j))] :=
  ⟨d.decomposition.boundary f,d.decomposition.closing f⟩

end Division

/-- Task C1 for a positive numbered disk. The diagonal need only be present
and internal. No injectivity of the development or metric tightness is used. -/
theorem task_C1 (gap : i+1 < j) (jn : j ≤ n) (off : 0 < i ∨ j < n)
    (edge : Link M.pattern.faces i j) : Nonempty (Division M i j) := by
  obtain ⟨P,Q,d⟩ := split_edge (H:=M.pattern) (i:=i) (j:=j) ⟨edge,gap,jn,off⟩ M.pos
  obtain ⟨C,A,B,c,r,l,v⟩ := d.parts (M:=M)
  exact ⟨d.inner,P,Q,C,A,B,c,r,l,v⟩

def Insertion.result (g : Insertion M i j H) : Model n := ⟨H,M.p,g.positive⟩

theorem Insertion.divide (g : Insertion M i j H)
    (gap : i+1 < j) (jn : j ≤ n) (off : 0 < i ∨ j < n) :
    Nonempty (Division g.result i j) :=
  task_C1 (M:=g.result) gap jn off g.edge

theorem split_visible (gap : i+1 < j) (jn : j ≤ n) (off : 0 < i ∨ j < n)
    (visible : VisibleDiagonal M.dev M.marks M.mark n i j) :
    ∃ H : Pattern n, ∃ g : Insertion M i j H, Nonempty (Division g.result i j) := by
  obtain ⟨H,g⟩ := insert_visible (M:=M) (by omega) jn visible
  exact ⟨H,g,g.divide gap jn off⟩

/-- Keep the insertion, including trace transfer and equality of the marked
metrics, together with the actual division along the tight edge. -/
theorem selected_split {z : Presentation n} {b cap w : Moments.Table}
    (winner : Winner b cap w z) (pos : StrictFaces z.1.faces z.2)
    (size : 3 ≤ n) (weights : PositiveWeights n w) (ultra : UltraBounds n b) :
    let M := Model.mk z.1 z.2 pos
    ∃ i j H, ∃ g : Insertion M i j H, Nonempty (Division g.result i j) ∧
      cornerDist H.faces n z.2 i j = b i j ∧ length (z.2 i) (z.2 j) = b i j := by
  obtain ⟨i,j,H,gap,jn,off,g,h,u⟩ := selected_insertion winner pos size weights ultra
  exact ⟨i,j,H,g,g.divide gap jn off,h,u⟩

end UltrametricPotentials.Moments.Flip
