import PositiveMinimum
import MaterialTopology
/-! The first and fifth triangles of a fan can cover the same planar triangle.
Their centroids are separated by the intrinsic metric. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Realize
open Intrinsic Perturb Vary Collapse Present Reduce Finset
open scoped Classical
variable {n i j k l m r a b c d : ℕ} {K H : Faces} {A B I J : Finset ℕ}
    {x y : Node} {p : Config} {T : Pattern n} {t : ℝ}

namespace Overlap

def points : Config := fun i =>
  if i = 1 ∨ i = 5 then (1,0) else
  if i = 2 ∨ i = 6 then (0,1) else
  if i = 3 then (-1,0) else
  if i = 4 then (0,-1) else (0,0)

theorem positive : PositiveFan points 6 := by
  refine ⟨by decide,?_⟩
  intro i hi hn
  have h : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl <;> norm_num [points,area,Tight.orient]

def disk : Model 6 := ⟨fanPattern (by decide),points,fan_strict positive⟩

def interior (k : ℕ) := node3 0 k (k+1) (1/3) (1/3)

theorem interior_in (lo : 0 < k) (hi : k < 6) :
    interior k ∈ domain disk.pattern.faces := by
  have m : k ∈ Ico 1 6 := mem_Ico.mpr ⟨lo,hi⟩
  exact ⟨fanFace k,mem_image_of_mem fanFace m,
    node_simplex lo (Nat.lt_succ_self k) (by norm_num) (by norm_num) (by norm_num)⟩

theorem developed (lo : 0 < k) (hi : k < 6) :
    disk.dev (disk.put (interior k)) = mix3 (points 0) (points k) (points (k+1)) (1/3) (1/3) := by
  rw [Model.dev,disk.raw_put (interior_in lo hi)]
  exact node_place points (by decide : 0 ≤ 6) hi.le (show k+1 ≤ 6 by omega) _ _

theorem overlapping_interiors :
    disk.dev (disk.put (interior 1)) = disk.dev (disk.put (interior 5)) ∧
    0 < dist (disk.put (interior 1)) (disk.put (interior 5)) := by
  constructor
  · rw [developed (k:=1) (by decide) (by decide),developed (k:=5) (by decide) (by decide)]
    rfl
  apply dist_pos.mpr
  intro eq
  have E := congrArg disk.raw eq
  rw [disk.raw_put (interior_in (k:=1) (by decide) (by decide)),
      disk.raw_put (interior_in (k:=5) (by decide) (by decide))] at E
  have z := congrFun E 1
  norm_num [interior,node3,corner] at z

theorem coincident_marks :
    disk.dev (disk.mark 1) = disk.dev (disk.mark 5) ∧ 0 < dist (disk.mark 1) (disk.mark 5) := by
  constructor
  · rw [disk.dev_mark (by decide : 1 ≤ 6),disk.dev_mark (by decide : 5 ≤ 6)]
    rfl
  exact dist_pos.mpr fun h => (by decide : 1 ≠ 5) (disk.distinct (by decide) (by decide) h)

theorem fan_image (lo : 0 < k) (hi : k < 6) :
    disk.dev '' disk.tile (fanFace k) = tri (points 0) (points k) (points (k+1)) := by
  have m : k ∈ Ico 1 6 := mem_Ico.mpr ⟨lo,hi⟩
  have f : fanFace k ∈ disk.pattern.faces := mem_image_of_mem fanFace m
  exact disk.triangle_exact lo (Nat.lt_succ_self k) f

theorem same_image :
    disk.tile (fanFace 1) ∈ disk.faces ∧ disk.tile (fanFace 5) ∈ disk.faces ∧
    disk.tile (fanFace 1) ≠ disk.tile (fanFace 5) ∧
    disk.dev '' disk.tile (fanFace 1) = disk.dev '' disk.tile (fanFace 5) := by
  refine ⟨disk.tile_mem (mem_image_of_mem fanFace (by decide : 1 ∈ Ico 1 6)),
    disk.tile_mem (mem_image_of_mem fanFace (by decide : 5 ∈ Ico 1 6)),?_,?_⟩
  · intro eq
    have h : disk.mark 1 ∈ disk.tile (fanFace 1) :=
      (disk.mark_tile (by decide : 1 ≤ 6)).mpr (by decide)
    rw [eq,disk.mark_tile (by decide : 1 ≤ 6)] at h
    exact (by decide : 1 ∉ fanFace 5) h
  rw [fan_image (k:=1) (by decide) (by decide),fan_image (k:=5) (by decide) (by decide)]
  rfl

end Overlap

end UltrametricPotentials.Moments.Realize
