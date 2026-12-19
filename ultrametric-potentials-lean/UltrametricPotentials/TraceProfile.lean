import InputTraces
import BinaryMaps
import FlatLimit

/-!
# A two-label field on a flattening triangle

The vertices are (0,0), (1,0), (2,h) with labels 1,0,1. The same field
works for every height. Its weight at label 1 depends only on the
horizontal coordinate z. The factor 11/10 is below the allowed 2/√3.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Perturb Vary Collapse Present Reduce Realize Finset Filter Topology

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {J : Set (ℕ × ℕ)}
namespace TraceTest
open FlatLimit TwoLabel

def profile (z : ℝ) : ℝ := min 1 (max (1-z) (11/10*(z-1)))

theorem profile_range (z : ℝ) : profile z ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨le_min zero_le_one ?_, min_le_left _ _⟩
  rcases le_total z 1 with h|h
  · exact le_max_of_le_left (sub_nonneg.mpr h)
  exact le_max_of_le_right (mul_nonneg (by norm_num) (sub_nonneg.mpr h))

theorem profile_lip (z w : ℝ) : |profile z - profile w| ≤ diskK * |z-w| := by
  have bound : (11:ℝ)/10 ≤ diskK := by
    apply (le_div_iff₀ (show 0 < Real.sqrt 3 by positivity)).mpr
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  apply le_trans _ (mul_le_mul_of_nonneg_right bound (abs_nonneg _))
  have aux (a b : ℝ) : profile a - profile b ≤ 11/10 * |a-b| := by
    rw [sub_le_iff_le_add]
    unfold profile
    rcases le_total 1 (max (1-b) (11/10*(b-1))) with h|h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left (by positivity))
    rw [min_eq_right h]
    apply (min_le_right _ _).trans
    apply max_le
    · linarith only [neg_le_abs (a-b), abs_nonneg (a-b), le_max_left (1-b) (11/10*(b-1))]
    linarith only [le_abs_self (a-b), le_max_right (1-b) (11/10*(b-1))]
  exact abs_sub_le_iff.mpr ⟨aux z w, by rw [abs_sub_comm z w]; exact aux w z⟩

abbrev pattern := FlatLimit.tri

def colors (i : Fin 3) : Fin 2 := if i.val = 1 then 0 else 1

def horizontal (x : Point pattern.faces) : ℝ := (position (u 0) 2 x.val).1

theorem horizontal_eq (h : ℝ) (x : Point pattern.faces) :
    horizontal x = (position (u h) 2 x.val).1 := by
  simp only [horizontal, position]
  apply sum_congr rfl
  intro i _
  unfold u
  split_ifs <;> rfl

theorem horizontal_le (h : ℝ) (x y : Point pattern.faces) :
    |horizontal x - horizontal y| ≤ diskDist pattern.faces 2 (u h) x y := by
  rw [horizontal_eq h, horizontal_eq h]
  let f := position (u h) 2
  have a : length (f x.val) (f y.val) ≤ diskDist pattern.faces 2 (u h) x y := by
    apply le_csInf (show {s | Vary.Path (cells pattern.faces) f x.val y.val s}.Nonempty
      from pattern.boundary.join x.property y.property f)
    exact fun _ w => Vary.Path.lower w
  apply le_trans _ ((prod_le_length _ _).trans a)
  rw [Prod.dist_eq, Real.dist_eq]
  exact le_max_left _ _

def field : FaceField pattern unitLabels := fun x => vector (profile (horizontal x))

theorem short (h : ℝ) (x y : Point pattern.faces) :
    dist (field x) (field y) ≤ diskK * diskDist pattern.faces 2 (u h) x y := by
  unfold field
  rw [vector_dist (profile_range _) (profile_range _)]
  exact (profile_lip _ _).trans (mul_le_mul_of_nonneg_left (horizontal_le h x y) diskK_pos.le)

theorem at_corner (i : ℕ) (hi : i ≤ 2) :
    field (pattern.boundary.vertex hi) = targets unitLabels colors (index 2 i) := by
  rw [targets, ← vector_bit]
  apply congrArg vector
  change profile (position (u 0) 2 (corner i)).1 = _
  rw [position_corner _ hi]
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    norm_num [profile, u, bit, colors, index]

theorem horizontal_rim (s : RimSide 2 i j) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    horizontal (rimPoint pattern s ht) = (1-t)*(u 0 i).1 + t*(u 0 j).1 := by
  have bd : i ≤ 2 ∧ j ≤ 2 := by rcases s with ⟨a,b⟩|⟨a,b⟩ <;> constructor <;> omega
  change (position (u 0) 2 (edgePoint i j t)).1 = _
  rw [on_edge bd.1 bd.2]
  rfl

theorem first_trace (s : RimSide 2 0 1) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    field (rimPoint pattern s ht) =
      MassVector.blend (targets unitLabels colors (index 2 0))
        (targets unitLabels colors (index 2 1)) t := by
  apply vector_affine _ _ (profile_range _) ht
  rw [horizontal_rim]
  norm_num [u, colors, index, bit, profile]
  rw [max_eq_left (by linarith [ht.2]), min_eq_right (by linarith [ht.1])]

end TraceTest
end UltrametricPotentials.Moments.Flip
