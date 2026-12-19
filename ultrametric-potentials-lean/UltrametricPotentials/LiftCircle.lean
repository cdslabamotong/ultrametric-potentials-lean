import LiftFaces

/-! Return to the unperturbed paraboloid to certify empty circumdisks
and retention of every site. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Delaunay
open Moments EligibleGraph Finset
open scoped Classical

variable {n : ℕ} {p : Sites n} {h w : Fin n → ℝ} {i j k l : Fin n}
  {f g : Plane → ℝ} {X : Plane} {S T : Set (Fin n)}

def paraboloid (p : Sites n) (i : Fin n) : ℝ := (p i).1^2 + (p i).2^2

theorem Lower.circle (u : Lower p w i j k) (r : Refines p (paraboloid p) w) :
    OnEmptyCircle p {i,j,k} := by
  have below := r.original u.2
  obtain ⟨a,b,c,eq⟩ := flat_sheet p (paraboloid p) i j k
  let O : Plane := (a/2,b/2)
  let R := c + (a/2)^2 + (b/2)^2
  have d (l) : distSq O (p l) - R =
      paraboloid p l - sheet p (paraboloid p) i j k (p l) := by
    rw [eq]
    simp only [distSq,O,R,paraboloid]
    ring
  refine ⟨O,R,fun l => sub_nonneg.mp ((d l).symm ▸ sub_nonneg.mpr (below l)),?_⟩
  intro l m
  exact sub_eq_zero.mp ((d l).trans (sub_eq_zero.mpr (sheet_on u.1 _ m).symm))

/-- A site inside a cell on an empty circle is one of the generating
sites, even if other sites lie on the same circle. -/
theorem site_in_cell (hp : Function.Injective p) (u : OnEmptyCircle p S) (i : Fin n) :
    p i ∈ cell p S ↔ i ∈ S := by
  refine ⟨fun m => ?_,in_cell p⟩
  by_contra no
  obtain ⟨O,r,out,on⟩ := u
  let f (x : Plane) := distSq (p i) x - (distSq O x - r)
  have flat : Flat f := by
    refine ⟨2*(O.1-(p i).1),2*(O.2-(p i).2),
      (p i).1^2+(p i).2^2-O.1^2-O.2^2+r,fun x => ?_⟩
    simp only [f,distSq]
    ring
  have gt (l) (a : l ∈ S) : 0 < f (p l) := by
    simp only [f,on l a,sub_self,sub_zero]
    exact distSq_pos (hp.ne (fun e => no (e.symm ▸ a)))
  have le : f (p i) ≤ 0 := by
    have z : distSq (p i) (p i) = 0 := by simp [distSq]
    exact sub_nonpos.mpr (z.le.trans (sub_nonneg.mpr (out i)))
  have a : 0 ≤ f (p i) ∧ (0 = f (p i) → p i ∈ (∅ : Set Plane)) := by
    refine (flat_const 0).compare flat convex_empty ?_ m
    rintro _ ⟨l,hl,rfl⟩
    exact ⟨(gt l hl).le,fun e => ((gt l hl).ne e).elim⟩
  exact a.2 (le_antisymm a.1 le)

end UltrametricPotentials.Delaunay
