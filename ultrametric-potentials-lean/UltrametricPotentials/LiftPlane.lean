import EligibleEmbedding
import FlipGeometry

/-! Affine minorants of finite height data on the Euclidean plane. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Delaunay
open Moments EligibleGraph Finset
open scoped Classical

variable {n : ℕ} {p : Sites n} {h w : Fin n → ℝ} {i j k l : Fin n}
  {f g : Plane → ℝ} {X : Plane} {S T : Set (Fin n)}

/-- The placement contains three noncollinear sites. -/
def Spans (p : Sites n) : Prop := ∃ i j k, area (p i) (p j) (p k) ≠ 0

def Flat (f : Plane → ℝ) : Prop :=
  ∃ a b c : ℝ, ∀ x : Plane, f x = a*x.1 + b*x.2 + c

def Below (p : Sites n) (h : Fin n → ℝ) (f : Plane → ℝ) : Prop :=
  ∀ i, f (p i) ≤ h i

/-- The affine interpolant of the heights at three noncollinear sites. -/
def sheet (p : Sites n) (h : Fin n → ℝ) (i j k : Fin n) (x : Plane) : ℝ :=
  (area (p j) (p k) x * h i + area (p k) (p i) x * h j + area (p i) (p j) x * h k) /
    area (p i) (p j) (p k)

theorem flat_const (r : ℝ) : Flat (fun _ => r) :=
  ⟨0,0,r,fun x => by ring⟩

theorem flat_area (A B : Plane) : Flat (area A B) := by
  refine ⟨A.2-B.2,B.1-A.1,A.1*B.2-A.2*B.1,fun x => ?_⟩
  unfold area Tight.orient
  ring

theorem Flat.tilt (u : Flat f) (v : Flat g) (t : ℝ) : Flat (fun x => f x + t*g x) := by
  obtain ⟨a,b,c,e⟩ := u
  obtain ⟨r,s,q,d⟩ := v
  refine ⟨a+t*r,b+t*s,c+t*q,fun x => ?_⟩
  simp only [e,d]
  ring

theorem Flat.along (u : Flat f) (A B : Plane) (t : ℝ) :
    f (interpolate A B t) = (1-t)*f A + t*f B := by
  obtain ⟨a,b,c,e⟩ := u
  simp only [e,interpolate]
  ring

theorem flat_sheet (p : Sites n) (h : Fin n → ℝ) (i j k : Fin n) :
    Flat (sheet p h i j k) := by
  obtain ⟨a,b,c,e⟩ := flat_area (p j) (p k)
  obtain ⟨d,r,s,v⟩ := flat_area (p k) (p i)
  obtain ⟨u,w,z,m⟩ := flat_area (p i) (p j)
  let D := area (p i) (p j) (p k)
  refine ⟨(a*h i+d*h j+u*h k)/D,(b*h i+r*h j+w*h k)/D,
    (c*h i+s*h j+z*h k)/D,fun x => ?_⟩
  unfold D sheet
  simp only [e x,v x,m x]
  ring

theorem sheet_on (pos : 0 < area (p i) (p j) (p k)) (h : Fin n → ℝ)
    (m : l ∈ ({i,j,k} : Set (Fin n))) : sheet p h i j k (p l) = h l := by
  have r : area (p k) (p i) (p j) = area (p i) (p j) (p k) :=
    (rotate (p k) (p i) (p j)).symm
  have q := rotate (p i) (p j) (p k)
  rcases (show l = i ∨ l = j ∨ l = k from m) with rfl|rfl|rfl <;>
    apply (div_eq_iff pos.ne').mpr <;> simp only [repeatLeft,repeatRight,r,q] <;> ring

theorem Flat.interpolate_three (u : Flat f) (pos : 0 < area (p i) (p j) (p k))
    (a : f (p i) = h i) (b : f (p j) = h j) (c : f (p k) = h k) :
    sheet p h i j k = f := by
  funext x
  unfold sheet
  apply (div_eq_iff pos.ne').mpr
  rw [← a,← b,← c]
  obtain ⟨r,s,t,d⟩ := u
  simp only [d,area,Tight.orient]
  ring

theorem Spans.off (u : Spans p) (ne : p i ≠ p j) :
    ∃ k, area (p i) (p j) (p k) ≠ 0 := by
  by_contra! no
  obtain ⟨a,b,c,nz⟩ := u
  have h1 : ((p j).1 - (p i).1) * area (p a) (p b) (p c) = 0 := by
    have e : ((p j).1 - (p i).1) * area (p a) (p b) (p c) =
        ((p c).1 - (p b).1) * area (p i) (p j) (p a) +
        ((p a).1 - (p c).1) * area (p i) (p j) (p b) +
        ((p b).1 - (p a).1) * area (p i) (p j) (p c) := by
      simp only [area,Tight.orient]
      ring
    rw [e,no a,no b,no c]
    ring
  have h2 : ((p j).2 - (p i).2) * area (p a) (p b) (p c) = 0 := by
    have e : ((p j).2 - (p i).2) * area (p a) (p b) (p c) =
        ((p c).2 - (p b).2) * area (p i) (p j) (p a) +
        ((p a).2 - (p c).2) * area (p i) (p j) (p b) +
        ((p b).2 - (p a).2) * area (p i) (p j) (p c) := by
      simp only [area,Tight.orient]
      ring
    rw [e,no a,no b,no c]
    ring
  exact ne (Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right nz)).symm
    (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right nz)).symm)

end UltrametricPotentials.Delaunay
