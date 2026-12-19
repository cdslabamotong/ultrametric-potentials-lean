import HullFamily

/-! Gluing for arbitrary E4 maps. Face-to-face intersection in E2
exhausts the possible overlaps, including vertex-only contacts. -/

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

theorem overlap (u : Triangulates p F) (ne : A ≠ B)
    (v : x ∈ cell p A.val) (w : x ∈ cell p B.val) :
    (∃ i, i ∈ A.val ∧ i ∈ B.val ∧ x = p i) ∨
    ∃ i j, OnLeft p A.val i j ∧ OnLeft p B.val j i ∧ x ∈ segment ℝ (p i) (p j) := by
  have h : x ∈ cell p (A.val ∩ B.val) := by
    rw [← u.meet ⟨_,A.property,Set.Subset.rfl⟩ ⟨_,B.property,Set.Subset.rfl⟩]
    exact ⟨v,w⟩
  by_cases s : (A.val ∩ B.val).Subsingleton
  · left
    obtain ⟨i,m⟩ : (A.val ∩ B.val).Nonempty := by
      by_contra z
      rw [Set.not_nonempty_iff_eq_empty.mp z,cell,Set.image_empty,convexHull_empty] at h
      exact h
    rw [s.eq_singleton_of_mem m,cell,Set.image_singleton,convexHull_singleton] at h
    exact ⟨i,m.1,m.2,h⟩
  right
  obtain ⟨i,a,j,c,e⟩ := Set.not_subsingleton_iff.mp s
  have d : A.val ≠ B.val := fun q => ne (Subtype.ext q)
  obtain ⟨i,j,g,f,_⟩ := crossing_of_shared (R:=fun _ _ => False) u A.property B.property
    d e a.1 c.1 a.2 c.2 id id
  rw [common_pair g f,cell_pair] at h
  exact ⟨i,j,g,f,h⟩

variable (a : Family p b F)

theorem Family.edge_agreement (hb : IsBottleneck p b) (u : Triangulates p F)
    (v : OnLeft p A.val i j) (w : OnLeft p B.val j i) :
    Set.EqOn (a.face A) (a.face B) (segment ℝ (p i) (p j)) := by
  intro x h
  obtain ⟨r,hr,rfl⟩ := EligibleGraph.mem_segment_iff.mp h
  by_cases e : Eligible p b i j
  · rw [a.trace hb u v.ends.1 v.ends.2.1 e hr,a.trace hb u w.ends.2.1 w.ends.1 e hr]
  exact a.seam hb u ⟨v,w,e,fun k => e (k.reverse hb)⟩ hr

theorem Family.agree (hb : IsBottleneck p b) (u : Triangulates p F) (A B : Face F) :
    Set.EqOn (a.face A) (a.face B) (cell p A.val ∩ cell p B.val) := by
  rintro x ⟨v,w⟩
  by_cases ne : A = B
  · rw [ne]
  rcases overlap u ne v w with ⟨i,g,h,rfl⟩|⟨i,j,g,h,m⟩
  · exact (a.site g).trans (a.site h).symm
  exact a.edge_agreement hb u g h m

/-- A common map must agree with each disk at every abstract point of
each numbered face, in particular at repeated occurrences. -/
def Glues (φ : Coordinates n) : Prop :=
  ∀ (D : (retained p b F).ConnectedComponent) (I : Finset ℕ), I ∈ (a D).pat.faces →
    ∀ v ∈ simplex I, φ (position (p ∘ (a D).label) (a D).N v) =
      (a D).map ((a D).sheet.model.put v)

def Family.paste (x : Plane) : Weights n :=
  if h : ∃ A : Face F, x ∈ cell p A.val then a.face h.choose x else 0

theorem Family.paste_face (hb : IsBottleneck p b) (u : Triangulates p F)
    (A : Face F) : Set.EqOn a.paste (a.face A) (cell p A.val) := by
  intro x h
  have ex : ∃ B : Face F, x ∈ cell p B.val := ⟨A,h⟩
  rw [Family.paste,dif_pos ex]
  exact a.agree hb u _ _ ⟨ex.choose_spec,h⟩

theorem Family.glues (hb : IsBottleneck p b) (u : Triangulates p F) :
    Glues a a.paste := by
  intro D I h v m
  obtain ⟨A,⟨q,lab⟩,_⟩ := (a D).sheet.face h
  have z : position (p ∘ (a D).label) (a D).N v ∈ cell p A.val := by
    rw [← (a D).sheet.develop h lab]
    exact ⟨v,m,rfl⟩
  rw [a.paste_face hb u A z,a.from_disk q]
  exact (a D).read_lift ⟨I,h,lab,m,rfl⟩


variable {a} {φ ψ : Coordinates n}

theorem Glues.face (h : Glues a φ) (A : Face F) : Set.EqOn φ (a.face A) (cell p A.val) := by
  intro x m
  let D := part p b A
  obtain ⟨I,⟨q,lab⟩,_⟩ := (a D).sheet.occurrence (belongs p b A)
  rw [← (a D).sheet.develop q lab] at m
  obtain ⟨v,f,rfl⟩ := m
  exact (h D I q v f).trans ((a D).read_lift ⟨I,q,lab,f,rfl⟩).symm

theorem Glues.unique (h : Glues a φ) (g : Glues a ψ) (u : Triangulates p F) :
    Set.EqOn φ ψ (convexHull ℝ (Set.range p)) := by
  intro x hx
  obtain ⟨S,m,v⟩ := (u.hull x).mp hx
  exact (h.face ⟨S,m⟩ v).trans (g.face ⟨S,m⟩ v).symm

theorem Glues.disk (h : Glues a φ) (D : (retained p b F).ConnectedComponent)
    (z : (a D).sheet.model.Space) :
    φ ((a D).sheet.model.dev z) = (a D).map z := by
  obtain ⟨I,m,v⟩ := (a D).sheet.model.raw_mem z
  have hz := h D I m _ v
  rw [(a D).sheet.model.put_raw] at hz
  exact hz

end UltrametricPotentials.Hull
