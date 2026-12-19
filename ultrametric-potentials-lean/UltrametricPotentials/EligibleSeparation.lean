import EligibleDiameter
/-!
# Separation by a difference of circle powers

The second edge can be any chord of a circle whose open disk contains
no sites. Other sites may lie on that circle. Strict emptiness is only
needed for the diameter disk of the first edge.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials
open Relation Finset
open scoped Classical

variable {n : ℕ} {p : Sites n} {b : Table n} {i j k l : Fin n}

namespace EligibleGraph
variable {A B C D X : Plane} {t : ℝ}

/-- Other sites may be cocircular with the endpoints. -/
def DelaunayEdge (p : Sites n) (k l : Fin n) : Prop :=
  k ≠ l ∧ ∃ (O : Plane) (r : ℝ), distSq O (p k) = r ∧ distSq O (p l) = r ∧
    ∀ a, r ≤ distSq O (p a)

theorem EmptyDiameter.delaunay (h : EmptyDiameter p i j) (ij : i ≠ j) :
    DelaunayEdge p i j := by
  refine ⟨ij,interpolate (p i) (p j) (1/2),distSq (p i) (p j) / 4,?_,?_,?_⟩
  · linarith only [power_center (p i) (p j) (p i),power_left (p i) (p j)]
  · linarith only [power_center (p i) (p j) (p j),power_right (p i) (p j)]
  intro k
  linarith only [power_center (p i) (p j) (p k),h.nonneg k]

/-- Affine separator for a diameter disk and an arbitrary circle.
The argument r is the squared radius. -/
def separator (A B O : Plane) (r : ℝ) (X : Plane) : ℝ :=
  power A B X - (distSq O X - r)

theorem separator_affine (A B O : Plane) (r : ℝ) (C D : Plane) (t : ℝ) :
    separator A B O r (interpolate C D t) =
      (1-t) * separator A B O r C + t * separator A B O r D := by
  simp only [separator,power,distSq,interpolate]
  ring

/-- For the two diameter disks, this is exactly the affine
difference of the two dot products. -/
theorem separator_diameters (A B C D X : Plane) :
    separator A B (interpolate C D (1/2)) (distSq C D / 4) X =
      power A B X - power C D X := by
  unfold separator
  linarith only [power_center C D X]

theorem separator_nonpos {O : Plane} {r : ℝ} (a : r ≤ distSq O A)
    (b : r ≤ distSq O B) (m : X ∈ segment ℝ A B) :
    separator A B O r X ≤ 0 := by
  obtain ⟨t,ht,rfl⟩ := mem_segment_iff.mp m
  rw [separator_affine,separator,separator,power_left,power_right]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2)
    (sub_nonpos.mpr (sub_nonneg.mpr a))) (mul_nonpos_of_nonneg_of_nonpos ht.1
    (sub_nonpos.mpr (sub_nonneg.mpr b)))

theorem EmptyDiameter.one_strict (h : EmptyDiameter p i j) (kl : k ≠ l)
    (different : ({i,j} : Finset (Fin n)) ≠ {k,l}) :
    0 < power (p i) (p j) (p k) ∨ 0 < power (p i) (p j) (p l) := by
  by_cases m : k = i ∨ k = j
  · by_cases u : l = i ∨ l = j
    · exfalso
      rcases m with rfl|rfl <;> rcases u with e|e
      · exact kl e.symm
      · exact different (by rw [e])
      · exact different (by rw [e,Finset.pair_comm])
      · exact kl e.symm
    exact .inr (h l (fun a => u (.inl a)) (fun a => u (.inr a)))
  exact .inl (h k (fun a => m (.inl a)) (fun a => m (.inr a)))

theorem EmptyDiameter.separator_pos (h : EmptyDiameter p i j) (kl : k ≠ l)
    (different : ({i,j} : Finset (Fin n)) ≠ {k,l}) {O : Plane} {r : ℝ}
    (c : distSq O (p k) = r) (d : distSq O (p l) = r)
    (m : X ∈ openSegment ℝ (p k) (p l)) :
    0 < separator (p i) (p j) O r X := by
  obtain ⟨t,ht,rfl⟩ := mem_open_iff.mp m
  rw [separator_affine,separator,separator,c,d,sub_self,sub_zero,sub_zero]
  have ht' := sub_pos.mpr ht.2
  rcases h.one_strict kl different with a|a
  · exact add_pos_of_pos_of_nonneg (mul_pos ht' a) (mul_nonneg ht.1.le (h.nonneg l))
  exact add_pos_of_nonneg_of_pos (mul_nonneg ht'.le (h.nonneg k)) (mul_pos ht.1 a)

theorem EmptyDiameter.avoids (h : EmptyDiameter p i j) (f : DelaunayEdge p k l)
    (different : ({i,j} : Finset (Fin n)) ≠ {k,l}) :
    Disjoint (segment ℝ (p i) (p j)) (openSegment ℝ (p k) (p l)) := by
  obtain ⟨kl,O,r,c,d,out⟩ := f
  apply Set.disjoint_left.mpr
  intro x u v
  exact not_lt_of_ge (separator_nonpos (out i) (out j) u) (h.separator_pos kl different c d v)

/-- The full closed intersection consists precisely of common sites.
Writing it as an image retains the site indices for later gluing. -/
theorem EmptyDiameter.intersection (h : EmptyDiameter p i j) (f : DelaunayEdge p k l)
    (different : ({i,j} : Finset (Fin n)) ≠ {k,l}) :
    segment ℝ (p i) (p j) ∩ segment ℝ (p k) (p l) =
      p '' (({i,j} : Set (Fin n)) ∩ {k,l}) := by
  ext x
  constructor
  · rintro ⟨u,v⟩
    have e : x = p k ∨ x = p l := by
      by_contra bad
      apply Set.disjoint_left.mp (h.avoids f different) u
      exact mem_openSegment_of_ne_left_right (fun a => bad (.inl a.symm))
        (fun a => bad (.inr a.symm)) v
    rcases e with rfl|rfl
    · exact ⟨k,⟨(h.site_iff k).mp u,Or.inl rfl⟩,rfl⟩
    exact ⟨l,⟨(h.site_iff l).mp u,Or.inr rfl⟩,rfl⟩
  rintro ⟨a,⟨m,v⟩,rfl⟩
  refine ⟨(h.site_iff a).mpr m,?_⟩
  rcases (show a = k ∨ a = l from v) with rfl|rfl
  · exact left_mem_segment _ _ _
  · exact right_mem_segment _ _ _

end EligibleGraph
end UltrametricPotentials
