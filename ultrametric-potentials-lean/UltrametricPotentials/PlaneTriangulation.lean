import LiftBoundary

/-!
# Draft 8, Section 6.4, Task E2

A finite, face-to-face straight-line triangulation of the convex hull,
with exactly the original sites as vertices. One triangulation retains
every eligible pair. The construction uses no triangulation axiom.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Delaunay
open Moments EligibleGraph Finset
open scoped Classical

variable {n : ℕ} {p : Sites n} {h w : Fin n → ℝ} {i j k l : Fin n}
  {f g : Plane → ℝ} {X : Plane} {S T : Set (Fin n)}
variable {F : Finset (Set (Fin n))}

/-- A finite straight-line complex, specified by its maximal triangles.
The intersection and site conditions are imposed on all subfaces. -/
structure Triangulates (p : Sites n) (F : Finset (Set (Fin n))) : Prop where
  triangle : ∀ S ∈ F, ∃ i j k, S = {i,j,k} ∧ 0 < area (p i) (p j) (p k) ∧
    cell p S = Reduce.tri (p i) (p j) (p k)
  hull : ∀ X, X ∈ convexHull ℝ (Set.range p) ↔ ∃ S ∈ F, X ∈ cell p S
  meet : ∀ ⦃S T⦄, Subface F S → Subface F T → cell p S ∩ cell p T = cell p (S ∩ T)
  site : ∀ ⦃S⦄, Subface F S → ∀ i, p i ∈ cell p S ↔ i ∈ S
  vertices : ∀ i, ∃ S ∈ F, i ∈ S
  incidence : ∀ ⦃i j⦄, Edge F i j →
    ((∃ l, 0 < area (p i) (p j) (p l)) ↔ ∃! k, LeftFace p F i j k)
  boundary : ∀ ⦃i j⦄, BoundaryGap p i j → Edge F i j

def EmptyCircles (p : Sites n) (F : Finset (Set (Fin n))) : Prop :=
  ∀ S ∈ F, OnEmptyCircle p S

def Retains (F : Finset (Set (Fin n))) (p : Sites n) (b : Table n) : Prop :=
  ∀ ⦃i j⦄, Eligible p b i j → Edge F i j

theorem EmptyCircles.subface (u : EmptyCircles p F) (s : Subface F S) : OnEmptyCircle p S := by
  obtain ⟨T,m,d⟩ := s
  obtain ⟨O,r,out,on⟩ := u T m
  exact ⟨O,r,out,fun l a => on l (d a)⟩

theorem family_triangulates (hp : Function.Injective p) (span : Spans p)
    (gen : Generic p w) (r : Refines p (paraboloid p) w) :
    Triangulates p (family p w) := by
  have circ : EmptyCircles p (family p w) := fun _ m => family_circle r m
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro S m
    obtain ⟨i,j,k,h,rfl⟩ := mem_family.mp m
    exact ⟨i,j,k,rfl,h.1,cell_triangle h.1⟩
  · intro X
    exact ⟨fun a => family_cover span gen a,fun ⟨S,_,m⟩ => cell_subset p S m⟩
  · intro S T a b
    exact (subface_exposed gen a).meet (subface_exposed gen b)
  · intro S a i
    exact site_in_cell hp (circ.subface a) i
  · intro i
    obtain ⟨S,m,a⟩ := family_cover span gen
      (subset_convexHull ℝ (Set.range p) (Set.mem_range_self i))
    exact ⟨S,m,(site_in_cell hp (circ S m) i).mp a⟩
  · intro i j e
    exact ⟨side_incidence gen e,fun ⟨k,h,_⟩ => ⟨k,h.1⟩⟩
  intro i j h
  have m : interpolate (p i) (p j) (1/2) ∈ openSegment ℝ (p i) (p j) :=
    mem_open_iff.mpr ⟨_,by norm_num [Set.mem_Ioo],rfl⟩
  have a := cell_subset p ({i,j} : Set (Fin n))
  rw [cell_pair] at a
  obtain ⟨S,v,x⟩ := family_cover span gen (a (openSegment_subset_segment _ _ _ m))
  exact ⟨h.1,S,v,Set.pair_subset_iff.mpr (h.endpoints hp (circ S v) m x)⟩

theorem Triangulates.retains (u : Triangulates p F) (hp : Function.Injective p)
    (empty : EmptyCircles p F) {b : Table n} (hb : IsBottleneck p b) :
    Retains F p b := by
  intro i j e
  obtain ⟨S,m,a,d⟩ := forced_pair hp hb e (cells := ↑F) (fun _ v => empty _ v)
    (fun x h => (u.hull x).mp h)
  exact ⟨e.1,S,m,Set.pair_subset_iff.mpr ⟨a,d⟩⟩

theorem Triangulates.edge_site (u : Triangulates p F) (e : Edge F i j) (a : Fin n) :
    p a ∈ segment ℝ (p i) (p j) ↔ a = i ∨ a = j := by
  rw [← cell_pair,u.site e.2]
  rfl

theorem Triangulates.edge_meet (u : Triangulates p F) (e : Edge F i j) (d : Edge F k l) :
    segment ℝ (p i) (p j) ∩ segment ℝ (p k) (p l) =
      cell p (({i,j} : Set (Fin n)) ∩ {k,l}) := by
  rw [← cell_pair,← cell_pair]
  exact u.meet e.2 d.2

theorem Triangulates.interior (u : Triangulates p F) (e : Edge F i j)
    (left : ∃ k, 0 < area (p i) (p j) (p k)) (right : ∃ k, area (p i) (p j) (p k) < 0) :
    (∃! k, LeftFace p F i j k) ∧ ∃! l, LeftFace p F j i l := by
  obtain ⟨l,h⟩ := right
  exact ⟨(u.incidence e).mp left,(u.incidence e.reverse).mp
    ⟨l,by rw [Moments.flip]; exact neg_pos.mpr h⟩⟩

/-- The sites are fixed. Only the auxiliary heights used to choose
among triangles on a common circle change. -/
theorem task_E2 (hp : Function.Injective p) (span : Spans p) :
    ∃ F : Finset (Set (Fin n)), Triangulates p F ∧ EmptyCircles p F ∧
      ∀ b : Table n, IsBottleneck p b → Retains F p b := by
  obtain ⟨w,r,gen⟩ := generic_refinement p (paraboloid p)
  have tri := family_triangulates hp span gen r
  have empty : EmptyCircles p (family p w) := fun _ m => family_circle r m
  exact ⟨family p w,tri,empty,fun _ hb => tri.retains hp empty hb⟩

/-- Combined E1 and E2 with the bottleneck table also supplied. -/
theorem plane_data (hp : Function.Injective p) (span : Spans p) :
    ∃ (b : Table n) (F : Finset (Set (Fin n))),
      IsBottleneck p b ∧ PlaneGraph p b ∧ Triangulates p F ∧ EmptyCircles p F ∧ Retains F p b := by
  obtain ⟨b,hb⟩ := exists_bottleneck p
  obtain ⟨F,u,d,v⟩ := task_E2 hp span
  exact ⟨b,F,hb,task_E1 hp hb,u,d,v b hb⟩

end UltrametricPotentials.Delaunay
