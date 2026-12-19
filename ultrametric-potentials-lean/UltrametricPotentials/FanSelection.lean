import SelectedMinimum

/-!
# Global selection implies the fan comparison of Section 5.4
Every positive admissible fan in the perturbation argument is among the
competitors in the compact minimization, after translating and truncating.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Present
open Finset Collapse Vary Perturb Topology Filter
open scoped Classical
variable {n l i j k r : ℕ} {K L : Faces} {p q : Config} {b cap w : Moments.Table}

theorem fan_split (n : ℕ) (h : 0 < n) : Splits 0 n (fanFaces n) := by
  induction n with
  | zero => omega
  | succ i ih =>
    by_cases e : i = 0
    · subst i
      simpa [fanFaces] using (Splits.side 0)
    · have step : Ico 1 (i+1) = insert i (Ico 1 i) := by
        ext x
        simp only [mem_Ico,mem_insert]
        omega
      have t := Splits.cut (by omega : 0 < i) (Nat.lt_succ_self i)
        (ih (by omega)) (Splits.side i)
      rw [union_empty] at t
      rw [fanFaces,step,image_insert]
      exact t

def fanPattern (size : 2 ≤ n) : Pattern n :=
  ⟨fanFaces n,size,fan_split n (by omega)⟩

theorem fan_strict (h : PositiveFan q n) : StrictFaces (fanFaces n) q := by
  intro i j k ij jk m
  obtain ⟨r,hr,eq⟩ := mem_image.mp m
  obtain ⟨lo,hi⟩ := mem_Ico.mp hr
  have a : i ∈ fanFace r := by rw [eq]; simp
  have c : j ∈ fanFace r := by rw [eq]; simp
  have d : k ∈ fanFace r := by rw [eq]; simp
  simp only [fanFace,mem_insert,mem_singleton] at a c d
  have ii : i = 0 := by omega
  have jj : j = r := by omega
  have kk : k = r+1 := by omega
  rw [ii,jj,kk]
  exact h.2 _ lo hi

theorem fan_table (n : ℕ) (q : Config) :
    cornerDist (fanFaces n) n q = fanDist q n :=
  funext fun i => funext fun j => fan_distance_eq n q i j

theorem fan_admissible (f : FeasibleFan n b cap q) :
    Admissible (fanPattern f.positive.1) b cap q := by
  refine ⟨(fan_strict f.positive).weak,?_⟩
  change Within n b cap (cornerDist (fanFaces n) n q)
  rw [fan_table]
  exact f.bounds

theorem Global.fan {d : Moments.Table} (h : Global n b cap w d) (root : Plane) :
    Selected n b cap w d root := by
  intro q _ f
  have a := h (fanPattern f.positive.1) q (fan_admissible f)
  change Preferred n w d (cornerDist (fanFaces n) n q) at a
  rw [fan_table] at a
  exact a

theorem Winner.selected {z : Presentation n} (h : Winner b cap w z) :
    Selected n b cap w (table z) (z.2 0) := h.2.fan _

theorem exists_with_fan_comparison {T : Pattern n}
    (h : Admissible T b cap p) (w : Moments.Table) :
    ∃ z : Presentation n, Winner b cap w z ∧ Selected n b cap w (table z) (z.2 0) := by
  obtain ⟨z,hz⟩ := exists_from_competitor h w
  exact ⟨z,hz,hz.selected⟩

end UltrametricPotentials.Moments.Present
