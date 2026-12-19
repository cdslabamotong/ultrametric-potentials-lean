import TreeAssembly

/-! Restrict one intrinsic coordinate map to each of its closed planar
triangles. Lifts are selected separately for each face, including on
the boundary. No global inverse development is used. -/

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

structure Disk (p : Sites n) (b : Table n) (U : Finset (Face F)) where
  N : ℕ
  pat : Pattern N
  label : ℕ → Fin n
  sheet : Sheet p b U pat label
  map : pat.boundary.Space (p ∘ label) → Weights n
  valid : LocalWeights p b pat label map

variable (d : Disk p b U)

def Disk.Lift (A : Face F) (x : Plane) (v : Node) : Prop :=
  ∃ I ∈ d.pat.faces, I.image d.label = sites A ∧ v ∈ simplex I ∧
    position (p ∘ d.label) d.N v = x

theorem Disk.lift_exists (m : A ∈ U) (h : x ∈ cell p A.val) : ∃ v, d.Lift A x v := by
  obtain ⟨I,⟨a,lab⟩,_⟩ := d.sheet.occurrence m
  rw [← d.sheet.develop a lab] at h
  obtain ⟨v,e,g⟩ := h
  exact ⟨v,I,a,lab,e,g⟩

/-- Two lifts in the same original face represent one quotient point. -/
theorem Disk.same_point (h : d.Lift A x v) (g : d.Lift A x w) :
    d.sheet.model.put v = d.sheet.model.put w := by
  obtain ⟨I,a,la,e,rfl⟩ := h
  obtain ⟨J,c,lc,f,z⟩ := g
  have eq : I = J := d.sheet.unique a c (la.trans lc.symm)
  subst J
  apply dist_eq_zero.mp
  rw [d.sheet.model.put_dist a e f]
  change length (position (p ∘ d.label) d.N v) (position (p ∘ d.label) d.N w) = 0
  rw [z]
  simp [length,distSq]

/-- Only values on the specified planar face will be used. -/
def Disk.read (A : Face F) (x : Plane) : Weights n :=
  if h : ∃ v, d.Lift A x v then d.map (d.sheet.model.put h.choose) else 0

theorem Disk.read_lift (h : d.Lift A x v) :
    d.read A x = d.map (d.sheet.model.put v) := by
  have ex : ∃ z, d.Lift A x z := ⟨v,h⟩
  rw [Disk.read,dif_pos ex,d.same_point ex.choose_spec h]

theorem Disk.probability (m : A ∈ U) (a : x ∈ cell p A.val) :
    (∀ k, 0 ≤ d.read A x k) ∧ ∑ k, d.read A x k = 1 := by
  obtain ⟨v,h⟩ := d.lift_exists m a
  rw [d.read_lift h]
  exact ⟨d.valid.nonneg _,d.valid.total _⟩

theorem Disk.bound (m : A ∈ U) (a : x ∈ cell p A.val) (c : y ∈ cell p A.val) :
    cutNorm b (d.read A x - d.read A y) ≤ (2 / Real.sqrt 3) * euclidean x y := by
  obtain ⟨I,⟨u,lab⟩,_⟩ := d.sheet.occurrence m
  rw [← d.sheet.develop u lab] at a c
  obtain ⟨v,e,rfl⟩ := a
  obtain ⟨w,f,rfl⟩ := c
  rw [d.read_lift (v:=v) ⟨I,u,lab,e,rfl⟩,d.read_lift (v:=w) ⟨I,u,lab,f,rfl⟩]
  apply (d.valid.bound _ _).trans
  rw [d.sheet.model.put_dist u e f,site_length]
  exact le_rfl

end UltrametricPotentials.Hull
