import PositiveRealization
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz
/-! The topology of the metric quotient agrees with the original
barycentric topology. Face labels are recovered from the corner marks. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Realize
open Intrinsic Perturb Vary Collapse Present Reduce Finset
open scoped Classical
variable {n i j k l m r a b c d : ℕ} {K H : Faces} {A B I J : Finset ℕ}
    {x y : Node} {p : Config} {T : Pattern n} {t : ℝ}

namespace Model
variable (M : Model n)

theorem coordinate_bound (l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : M.Space, dist (M.raw x l) (M.raw y l) ≤ C * dist x y := by
  obtain ⟨C,c,h⟩ := coordinate_short M.pos l
  refine ⟨C,c,fun x y => ?_⟩
  rw [M.dist_raw]
  exact h.global_bound c M.pattern.boundary ⟨M.raw x,M.raw_mem x⟩ ⟨M.raw y,M.raw_mem y⟩

theorem raw_continuous : Continuous M.raw := by
  apply continuous_pi
  intro l
  obtain ⟨C,c,h⟩ := M.coordinate_bound l
  have f : LipschitzWith ⟨C,c⟩ (fun z => M.raw z l) := LipschitzWith.of_dist_le_mul h
  exact f.continuous

def readPoint : M.Space ≃ Point M.pattern.faces where
  toFun z := ⟨M.raw z,M.raw_mem z⟩
  invFun := M.pattern.boundary.project M.p
  left_inv z := (M.pattern.boundary.projection_onto M.p z).choose_spec
  right_inv x := by
    apply Subtype.ext
    change M.raw (M.pattern.boundary.project M.p x) = x.val
    exact ((congrArg M.raw (projected M.pattern.boundary M.p x.property)).symm).trans
      (M.raw_put x.property)

/-- The actual quotient map is a homeomorphism for the subspace
topology on the union of the abstract simplices. -/
def materialHomeomorph : Point M.pattern.faces ≃ₜ M.Space := by
  letI : CompactSpace M.Space := ⟨M.compact⟩
  have c : Continuous M.readPoint := M.raw_continuous.subtype_mk M.raw_mem
  exact (Continuous.homeoOfEquivCompactToT2 c).symm

theorem homeomorph_project (x : Point M.pattern.faces) :
    M.materialHomeomorph x = M.pattern.boundary.project M.p x := rfl

theorem project_continuous : Continuous (M.pattern.boundary.project M.p) :=
  M.materialHomeomorph.continuous

theorem face_injective : Set.InjOn M.tile (↑M.pattern.faces : Set (Finset ℕ)) := by
  intro A ha B hb h
  ext i
  by_cases hi : i ≤ n
  · rw [← M.mark_tile hi,← M.mark_tile hi,h]
  exact iff_of_false (fun e => hi (mem_vertices.mp (M.pattern.face_bound ha e)))
    (fun e => hi (mem_vertices.mp (M.pattern.face_bound hb e)))

theorem face_count : M.faces.card = M.pattern.faces.card :=
  card_image_iff.mpr M.face_injective

theorem triangle_exact (ij : i < j) (jk : j < k)
    (m : ({i,j,k} : Finset ℕ) ∈ M.pattern.faces) :
    M.dev '' M.tile {i,j,k} = tri (M.p i) (M.p j) (M.p k) := by
  have kn : k ≤ n := mem_vertices.mp (M.pattern.face_bound m (by simp))
  rw [← triangle_image ij jk kn M.p]
  ext q
  constructor
  · rintro ⟨u,h,rfl⟩
    exact ⟨M.raw u,h,rfl⟩
  rintro ⟨x,h,rfl⟩
  exact ⟨M.put x,M.put_tile m (Finset.Subset.refl _) h,M.dev_put m h⟩

end Model

end UltrametricPotentials.Moments.Realize
