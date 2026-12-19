import HullRead

/-! Values on sites and on both kinds of shared edges. A glued edge uses
one abstract segment. A cut edge uses the prescribed affine value. -/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Hull
open Delaunay Dual Assembly Finset
open scoped Classical
open Moments.Reduce Moments.Flip Moments.Collapse Moments.Present
open Moments.Perturb Moments.Vary
variable {n : ℕ} {p : Sites n} {b : Table n} {F : Finset (Set (Fin n))}
  {A B C : Face F} {i j k : Fin n} {U : Finset (Face F)}
  {s t : ℕ} {r : ℝ} {x y z : Plane} {I J : Finset ℕ} {v w : Node}

theorem reverse_parameter (x y : Plane) (r : ℝ) :
    interpolate y x (1-r) = interpolate x y r := by
  ext <;> simp only [interpolate] <;> ring

theorem reverse_line (i j : Fin n) (r : ℝ) :
    lineWeights j i (1-r) = lineWeights i j r := by
  funext k
  simp only [lineWeights]
  ring

variable (d : Disk p b U)

theorem Disk.site (m : A ∈ U) (a : i ∈ A.val) : d.read A (p i) = vertex i := by
  obtain ⟨I,⟨u,lab⟩,_⟩ := d.sheet.occurrence m
  have e : i ∈ I.image d.label := by rw [lab]; exact Set.mem_toFinset.mpr a
  obtain ⟨s,h,rfl⟩ := mem_image.mp e
  have hs := (d.pat.split.indices u h).2
  rw [d.read_lift (x:=p (d.label s)) (v:=corner s) ⟨I,u,lab,corner_mem.mpr h,position_corner _ hs⟩]
  exact d.valid.mark s hs

theorem Disk.edge (a : I ∈ d.pat.faces) (lab : I.image d.label = sites A)
    (v : s ∈ I) (w : t ∈ I) (ne : s ≠ t) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    d.read A (interpolate (p (d.label s)) (p (d.label t)) r) =
      d.map (d.sheet.model.put (edgePoint s t r)) := by
  have sub : ({s,t} : Finset ℕ) ⊆ I := by
    intro k h
    rcases mem_insert.mp h with rfl|h
    · exact v
    rw [mem_singleton.mp h]
    exact w
  refine d.read_lift ⟨I,a,lab,enlarge (edge_point ne hr) sub,?_⟩
  exact on_edge (d.pat.split.indices a v).2 (d.pat.split.indices a w).2 _ _

theorem Disk.directed_trace (u : Triangulates p F) (m : A ∈ U) (v : OnLeft p A.val i j)
    (e : Eligible p b i j) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    d.read A (interpolate (p i) (p j) r) = lineWeights i j r := by
  obtain ⟨I,s,t,a,lab,w,rfl,rfl⟩ := d.sheet.lift_side u m v
  rw [d.edge a lab w.ends.1 w.ends.2.1 w.ends.2.2 hr]
  exact d.valid.trace s t ⟨I,a,w⟩ e r hr

theorem Disk.trace (hb : IsBottleneck p b) (u : Triangulates p F) (m : A ∈ U)
    (a : i ∈ A.val) (c : j ∈ A.val) (e : Eligible p b i j) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    d.read A (interpolate (p i) (p j) r) = lineWeights i j r := by
  rcases side_or u A.property a c e.1 with v|v
  · exact d.directed_trace u m v e hr
  rw [← reverse_parameter,← reverse_line]
  exact d.directed_trace u m v (e.reverse hb) (unit_reverse hr)

/-- The parameter is kept in the same order in both simplices. There
is no affine trace assumption on this ineligible edge. -/
theorem Disk.seam (hb : IsBottleneck p b) (u : Triangulates p F) (m : A ∈ U)
    (e : Across p b A i j B) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    d.read A (interpolate (p i) (p j) r) = d.read B (interpolate (p i) (p j) r) := by
  obtain ⟨I,J,s,t,a,c,la,lb,v,w,rfl,rfl⟩ := d.sheet.glue hb u m e
  rw [d.edge a la v.ends.1 v.ends.2.1 v.ends.2.2 hr,
      d.edge c lb w.ends.2.1 w.ends.1 v.ends.2.2 hr]

end UltrametricPotentials.Hull
