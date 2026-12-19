import InductionBounds
import SplitExamples
/-! Exact tests of a tight cut, repeated labels, boundary caps, insertion and overlapping developments. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j k l m r a b : ℕ} {M : Model n} {H : Pattern n} {p : Config}
  {A B C : Arm (Fin (n+1))} {L R : Faces} {I J : Finset ℕ}

namespace MetricCheck

def pts : Config
  | 0 => (0,0)
  | 1 => (1,-1)
  | 2 => (1,0)
  | _ => (0,1)

theorem convex : PositivePolygon pts 3 := by
  refine ⟨by decide,?_⟩
  intro x hx y hy near z hz zx zy
  have sides : (x=0 ∧ y=1) ∨ (x=1 ∧ y=2) ∨ (x=2 ∧ y=3) ∨ (x=3 ∧ y=0) := by omega
  have corner : z=0 ∨ z=1 ∨ z=2 ∨ z=3 := by omega
  rcases sides with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases corner with rfl|rfl|rfl|rfl <;>
    first | solve | omega
          | norm_num [area,Tight.orient,pts]

def disk : Model 3 := ⟨fanPattern (by decide),pts,fan_strict convex.is_fan⟩
def label (k : ℕ) := if k = 3 then 1 else k
def cost (i j : ℕ) : ℝ := if label i = label j then 0 else 1
def caps (i j : ℕ) : ℝ :=
  if i = 0 ∧ j = 2 then 0 else cornerDist disk.pattern.faces 3 disk.p i j

theorem ultra : UltraBounds 3 cost := by
  constructor
  · intro x _ y _
    simp [cost,eq_comm]
  intro x _ y _ z _
  by_cases eq : label x = label z
  · exact le_max_of_le_right (by simp [cost,eq])
  apply le_max_of_le_left
  rw [cost,cost,if_neg eq]
  split <;> norm_num

theorem dist_eq (hi : i ≤ 3) (hj : j ≤ 3) :
    cornerDist disk.pattern.faces 3 disk.p i j = length (pts i) (pts j) := by
  change cornerDist (fanFaces 3) 3 pts i j = _
  rw [fan_distance_eq,convex.fan_distance hi hj]
  rfl

theorem lower : LowerTable disk cost := by
  intro x hx y hy
  rw [dist_eq hx hy]
  have a : x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by omega
  have b : y=0 ∨ y=1 ∨ y=2 ∨ y=3 := by omega
  rcases a with rfl|rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl|rfl <;>
    norm_num [cost,label,length,distSq,pts]

theorem tight : cornerDist disk.pattern.faces 3 disk.p 0 2 = cost 0 2 := by
  rw [dist_eq (by decide) (by decide)]
  norm_num [pts,cost,label,length,distSq]

theorem bounds : Within 3 cost caps (cornerDist disk.pattern.faces 3 disk.p) := by
  intro x y lt hy
  refine ⟨lower x (lt.le.trans hy) y hy,?_⟩
  intro side
  have h : ¬ (x=0 ∧ y=2) := by unfold IsSide at side; omega
  exact le_of_eq (if_neg h).symm

theorem divided : ∃ d : Division disk 0 2, Inherited d cost caps ∧
    ChildInput d.left (symbolTable 3 cost) ∧ ChildInput d.right (symbolTable 3 cost) ∧
    cornerDist d.first.faces 2 d.left.child.p 2 0 = 1 ∧
    cornerDist d.second.faces 2 d.right.child.p 2 0 = 1 := by
  have edge : Link disk.pattern.faces 0 2 :=
    ⟨by decide,fanFace 1,mem_image_of_mem fanFace (by decide : 1 ∈ Ico 1 3),
      by decide,by decide⟩
  obtain ⟨d⟩ := task_C1 (M:=disk) (by decide) (by decide) (by decide) edge
  have h := d.inherit_bounds bounds ultra tight
  obtain ⟨l,r⟩ := h.inputs ultra (fun _ hk => lower.diagonal hk)
  have eq : cost 0 2 = 1 := by norm_num [cost,label]
  exact ⟨d,h,l,r,d.seam_lengths.1.trans (tight.trans eq),d.seam_lengths.2.trans (tight.trans eq)⟩

theorem cap_change :
    cost 1 3 = 0 ∧ caps 0 2 = 0 ∧ arcCaps 3 0 2 cost caps 0 2 = 1 ∧
      arcCaps 3 2 2 cost caps 0 2 = 1 ∧ arcCaps 3 2 2 cost caps 1 2 = caps 0 3 := by
  norm_num [arcCaps,alongArc,around,cost,label,caps]

/-- The terminal copy of the original crossing chord has length four. -/
theorem pentagon : ∃ H : Pattern 4, ∃ g : Insertion Pentagon.disk 1 4 H,
    ∃ d : Division g.result 1 4, cornerDist d.first.faces 3 d.left.child.p 3 0 = 4 ∧
    cornerDist d.second.faces 2 d.right.child.p 2 0 = 4 := by
  obtain ⟨_,H,g,⟨d⟩⟩ := SplitCheck.pentagon_split
  have e : length (g.result.p 1) (g.result.p 4) = 4 := by
    change length (Pentagon.p 1) (Pentagon.p 4) = 4
    norm_num [length,distSq,Pentagon.p]
    rw [show (16:ℝ) = 4^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]
  have h := d.parent_length.trans e
  exact ⟨H,g,d,d.seam_lengths.1.trans h,d.seam_lengths.2.trans h⟩

/-- Distinct material marks with equal developed positions stay separated. -/
theorem overlap : ∃ d : Division Overlap.disk 0 5,
    d.left.child.p 1 = d.left.child.p 5 ∧
    0 < dist (d.left.child.mark 1) (d.left.child.mark 5) := by
  have edge : Link Overlap.disk.pattern.faces 0 5 :=
    ⟨by decide,fanFace 4,mem_image_of_mem fanFace (by decide : 4 ∈ Ico 1 6),
      by decide,by decide⟩
  obtain ⟨d⟩ := task_C1 (M:=Overlap.disk) (by decide) (by decide) (by decide) edge
  refine ⟨d,?_,?_⟩
  · rfl
  rw [← d.left_isometry.dist_eq,d.left.mark (by decide : 1 ≤ 5-0),
    d.left.mark (by decide : 5 ≤ 5-0)]
  exact Overlap.coincident_marks.2

end MetricCheck

end UltrametricPotentials.Moments.Flip
