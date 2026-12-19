import LiftCircle

/-! A finite family of unordered vertex triples. Incidence is proved on
each side of an oriented edge, using the signs of the other sites. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Delaunay
open Moments EligibleGraph Finset
open scoped Classical

variable {n : ℕ} {p : Sites n} {h w : Fin n → ℝ} {i j k l : Fin n}
  {f g : Plane → ℝ} {X : Plane} {S T : Set (Fin n)}
variable {F : Finset (Set (Fin n))}

def family (p : Sites n) (w : Fin n → ℝ) : Finset (Set (Fin n)) :=
  univ.filter fun S => ∃ i j k, Lower p w i j k ∧ S = {i,j,k}

theorem mem_family : S ∈ family p w ↔ ∃ i j k, Lower p w i j k ∧ S = {i,j,k} := by
  simp [family]

def Subface (F : Finset (Set (Fin n))) (S : Set (Fin n)) : Prop :=
  ∃ T ∈ F, S ⊆ T

def Edge (F : Finset (Set (Fin n))) (i j : Fin n) : Prop :=
  i ≠ j ∧ Subface F {i,j}

/-- A triangle on the positive side of the directed edge i to j. -/
def LeftFace (p : Sites n) (F : Finset (Set (Fin n))) (i j k : Fin n) : Prop :=
  0 < area (p i) (p j) (p k) ∧ ({i,j,k} : Set (Fin n)) ∈ F

theorem Edge.reverse (e : Edge F i j) : Edge F j i :=
  ⟨e.1.symm,by rw [Set.pair_comm]; exact e.2⟩

theorem subface_exposed (gen : Generic p w) (m : Subface (family p w) S) :
    Exposed p w S := by
  obtain ⟨T,t,h⟩ := m
  obtain ⟨i,j,k,u,rfl⟩ := mem_family.mp t
  exact u.subface gen h

theorem left_iff (gen : Generic p w) :
    LeftFace p (family p w) i j k ↔ Lower p w i j k := by
  constructor
  · rintro ⟨d,m⟩
    have u := subface_exposed gen ⟨_,m,Set.Subset.rfl⟩
    exact u.lower (by simp) (by simp) (by simp) d
  exact fun h => ⟨h.1,mem_family.mpr ⟨i,j,k,h,rfl⟩⟩

/-- A strict upward tilt taking the first triangle's sheet to the
second would overshoot the height at the first apex. -/
theorem Lower.unique_left (u : Lower p w i j k) (v : Lower p w i j l)
    (gen : Generic p w) : k = l := by
  by_contra ne
  have other : l ∉ ({i,j,k} : Set (Fin n)) := by
    intro m
    have d := v.1
    rcases (show l = i ∨ l = j ∨ l = k from m) with rfl|rfl|rfl
    · simp at d
    · simp at d
    exact ne rfl
  let f := sheet p w i j k
  let t := (w l - f (p l)) / area (p i) (p j) (p l)
  have tp : 0 < t := div_pos (sub_pos.mpr (gen.strict u.2 other)) v.1
  have fl : Flat f := flat_sheet _ _ _ _ _
  have a : f (p i) = w i := sheet_on u.1 w (by simp)
  have b : f (p j) = w j := sheet_on u.1 w (by simp)
  have c : f (p k) = w k := sheet_on u.1 w (by simp)
  have d : f (p l) + t * area (p i) (p j) (p l) = w l := by
    unfold t
    rw [div_mul_cancel₀ _ v.1.ne',add_sub_cancel]
  have eq := (fl.tilt (flat_area (p i) (p j)) t).interpolate_three (h := w) v.1
    (by simp [a]) (by simp [b]) d
  have bound := v.2 k
  rw [eq] at bound
  exact not_le_of_gt (c ▸ lt_add_of_pos_right (f (p k)) (mul_pos tp u.1) :
    w k < f (p k) + t * area (p i) (p j) (p k)) bound

theorem side_incidence (gen : Generic p w) (e : Edge (family p w) i j)
    (pos : ∃ l, 0 < area (p i) (p j) (p l)) :
    ∃! k, LeftFace p (family p w) i j k := by
  obtain ⟨f,flat,below,eq⟩ := subface_exposed gen e.2
  obtain ⟨k,h⟩ := second_pivot flat below ((eq i).mpr (by simp)) ((eq j).mpr (by simp)) pos
  exact ⟨k,(left_iff gen).mpr h,fun l m => ((left_iff gen).mp m).unique_left h gen⟩

theorem family_cover (span : Spans p) (gen : Generic p w)
    (m : X ∈ convexHull ℝ (Set.range p)) : ∃ S ∈ family p w, X ∈ cell p S := by
  obtain ⟨i,j,k,h,x⟩ := lower_cover span gen m
  exact ⟨_,mem_family.mpr ⟨i,j,k,h,rfl⟩,x⟩

theorem family_circle (r : Refines p (paraboloid p) w) (m : S ∈ family p w) :
    OnEmptyCircle p S := by
  obtain ⟨i,j,k,h,rfl⟩ := mem_family.mp m
  exact h.circle r

end UltrametricPotentials.Delaunay
