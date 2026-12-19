import DualStar

/-! The lower neighbors of a vertex form a connected link. Values
which agree within each incident triangle agree throughout the link. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Dual
open Delaunay Moments Finset
open scoped Classical

variable {n : ℕ} {p : Sites n} {b : Table n} {F : Finset (Set (Fin n))}
  {i j k l a c : Fin n} {S T : Set (Fin n)} {h : Plane → ℝ}

def patch (p : Sites n) (F : Finset (Set (Fin n))) (h : Plane → ℝ) (i : Fin n)
    (Q : Fin n → Prop) : Set Plane :=
  ⋃ S ∈ (F.filter fun S => i ∈ S ∧ ∃ a ∈ S, h (p a) < h (p i) ∧ Q a), cell p S

theorem mem_patch {Q : Fin n → Prop} {X : Plane} :
    X ∈ patch p F h i Q ↔
    ∃ S ∈ F, i ∈ S ∧ X ∈ cell p S ∧ ∃ a ∈ S, h (p a) < h (p i) ∧ Q a := by
  unfold patch
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨S,m,x⟩
    obtain ⟨f,b,d⟩ := mem_filter.mp m
    exact ⟨S,f,b,x,d⟩
  rintro ⟨S,f,b,x,d⟩
  exact ⟨S,mem_filter.mpr ⟨f,b,d⟩,x⟩

theorem closed_patch (u : Triangulates p F) (h : Plane → ℝ) (i : Fin n)
    (Q : Fin n → Prop) : IsClosed (patch p F h i Q) := by
  unfold patch
  apply Finset.finite_toSet _ |>.isClosed_biUnion
  intro S s
  exact closed_cell u (mem_filter.mp s).1

theorem edge_patch (e : Edge F i j) (d : h (p j) < h (p i))
    {Q : Fin n → Prop} (q : Q j) {X : Plane} (x : X ∈ segment ℝ (p i) (p j)) :
    X ∈ patch p F h i Q := by
  obtain ⟨T,t,m⟩ := e.2
  obtain ⟨a,b⟩ := Set.pair_subset_iff.mp m
  rw [← cell_pair] at x
  exact mem_patch.mpr ⟨T,t,a,cell_mono p m x,j,b,d,q⟩

/-- The statement is phrased for a function on neighbors so it can
be used to extend a potential without choosing an angular ordering. -/
theorem lower_link (u : Triangulates p F) (f : Flat h) {Y : Type*} (g : Fin n → Y)
    (agree : ∀ S ∈ F, i ∈ S → ∀ x ∈ S, h (p x) < h (p i) →
      ∀ y ∈ S, h (p y) < h (p i) → g x = g y)
    (e : Edge F i j) (d : h (p j) < h (p i))
    (e' : Edge F i k) (d' : h (p k) < h (p i)) : g j = g k := by
  by_contra ne
  obtain ⟨r,hr,star⟩ := star_radius u i
  obtain ⟨A,ma,ba,da⟩ := near_lower f d hr
  obtain ⟨B,mb,bb,db⟩ := near_lower f d' hr
  let Q := fun x => g j = g x
  let L := patch p F h i Q
  let R := patch p F h i (fun x => ¬ Q x)
  have left : A ∈ L := edge_patch e d (Q := Q) rfl ma
  have right : B ∈ R := edge_patch e' d' (Q := fun x => ¬ Q x) ne mb
  have sub (a b : Fin n) : segment ℝ (p a) (p b) ⊆ convexHull ℝ (Set.range p) := by
    rw [← cell_pair]
    exact cell_subset _ _
  have hull := (convex_convexHull ℝ (Set.range p)).segment_subset (sub _ _ ma) (sub _ _ mb)
  have ball := (convex_box (p i) r).segment_subset ba bb
  have low := (lower_convex f (h (p i))).segment_subset (x := A) (y := B) da db
  have cover : segment ℝ A B ⊆ L ∪ R := by
    intro X m
    obtain ⟨S,s,x⟩ := (u.hull X).mp (hull m)
    obtain ⟨a,v,w⟩ := lower_vertex f x (low m)
    have b := star (ball m) S s x
    by_cases q : Q a
    · exact Or.inl (mem_patch.mpr ⟨S,s,b,x,a,v,w,q⟩)
    exact Or.inr (mem_patch.mpr ⟨S,s,b,x,a,v,w,q⟩)
  obtain ⟨X,m,x,y⟩ := isPreconnected_closed_iff.mp (segment_connected A B) L R
    (closed_patch u _ _ _) (closed_patch u _ _ _) cover
    ⟨A,left_mem_segment _ _ _,left⟩ ⟨B,right_mem_segment _ _ _,right⟩
  obtain ⟨S,s,si,sx,a,sa,ha,qa⟩ := mem_patch.mp x
  obtain ⟨T,t,ti,tx,b,tb,hb,qb⟩ := mem_patch.mp y
  have both : X ∈ cell p (S ∩ T) := by
    rw [← u.meet ⟨_,s,Set.Subset.rfl⟩ ⟨_,t,Set.Subset.rfl⟩]
    exact ⟨sx,tx⟩
  obtain ⟨v,⟨vs,vt⟩,hv⟩ := lower_vertex f both (low m)
  exact qb ((show g j = g a from qa).trans ((agree S s si a sa ha v vs hv).trans
    (agree T t ti v vt hv b tb hb)))

end UltrametricPotentials.Dual
