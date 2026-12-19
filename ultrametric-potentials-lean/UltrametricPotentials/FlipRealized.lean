import FlipWalk
/-! Flip the specified pair of material tiles on the actual walk quotient
from positive realization. No extra parametrization of the patch is an input. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Reduce Realize Finset
open scoped Classical
variable {n a b c d i j k l r : ℕ} {s t u : ℝ} (M : Model n)


theorem tile_image (m : ({a,b,c} : Finset ℕ) ∈ M.pattern.faces) :
    M.dev '' M.tile {a,b,c} = tri (M.p a) (M.p b) (M.p c) := by
  obtain ⟨i,j,k,_,ij,jk,_,e⟩ := M.pattern.split.face m
  rw [e,M.triangle_exact ij jk (e ▸ m)]
  have first : i ∈ ({a,b,c} : Finset ℕ) := by rw [e]; simp
  have second : j ∈ ({a,b,c} : Finset ℕ) := by rw [e]; simp
  have third : k ∈ ({a,b,c} : Finset ℕ) := by rw [e]; simp
  simp only [mem_insert,mem_singleton] at first second third
  have cases : (a=i ∧ b=j ∧ c=k) ∨ (a=j ∧ b=k ∧ c=i) ∨ (a=k ∧ b=i ∧ c=j) ∨
      (a=j ∧ b=i ∧ c=k) ∨ (a=k ∧ b=j ∧ c=i) ∨ (a=i ∧ b=k ∧ c=j) := by
    rcases first with u|u|u <;> rcases second with v|v|v <;>
      rcases third with w|w|w <;> subst i j k <;>
      first | exact False.elim ((lt_irrefl _) ij)
            | exact False.elim ((lt_irrefl _) jk)
            | exact False.elim ((lt_irrefl _) (ij.trans jk))
            | simp
  rcases cases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · rfl
  · exact (rotate_tri _ _ _).symm
  · exact rotate_tri _ _ _
  · exact (swap_tri _ _ _).symm
  · exact (tri_rev _ _ _).symm
  rw [← rotate_tri (M.p a) (M.p c) (M.p b),swap_tri (M.p b) (M.p c),rotate_tri (M.p a) (M.p b) (M.p c)]

theorem tile_injective {I : Finset ℕ} (m : I ∈ M.pattern.faces) :
    Set.InjOn M.dev (M.tile I) := by
  intro x hx y hy e
  apply dist_eq_zero.mp
  rw [M.tile_dist m hx hy,e,len_zero]

theorem side_image (m : ({a,b,c} : Finset ℕ) ∈ M.pattern.faces)
    (h : 0 < area (M.p a) (M.p b) (M.p c)) :
    seg (M.p a) (M.p b) ⊆ M.dev '' (M.tile {a,b,c} ∩ M.tile {a,d,b}) := by
  have ne : a ≠ b := by rintro rfl; simp at h
  have im : M.dev '' M.tile {a,b} = seg (M.p a) (M.p b) := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact M.edge_image_exact ⟨lt,_,m,by simp,by simp⟩
    rw [pair_comm,seg_swap]
    exact M.edge_image_exact ⟨gt,_,m,by simp,by simp⟩
  rw [← im]
  apply Set.image_mono
  apply Set.subset_inter <;> apply M.tile_mono <;> apply Realize.pair_subset <;> simp

theorem restore_pair {α : Type*} {F : Finset α} {U V : α} (m : U ∈ F) (k : V ∈ F) :
    insert U (insert V ((F.erase U).erase V)) = F := by
  ext W
  simp only [mem_insert,mem_erase]
  by_cases e : W = U
  · subst W; simp [m]
  by_cases g : W = V
  · subst W; simp [k]
  simp [e,g]

def newCells (a b c d : ℕ) : Finset (Set M.Space) :=
  let U := M.tile {a,b,c}
  let V := M.tile {a,d,b}
  splitCells ((M.faces.erase U).erase V) M.dev (U ∪ V) (M.p d) (M.p c) (M.p a) (M.p b)

/-- The full metric is preserved for arbitrary points on the disk, even
when a third face develops onto part of the quadrilateral. -/
theorem realized_metric (m : ({a,b,c} : Finset ℕ) ∈ M.pattern.faces)
    (k : ({a,d,b} : Finset ℕ) ∈ M.pattern.faces)
    (h : ConvexQuad (M.p a) (M.p b) (M.p c) (M.p d)) (x y : M.Space) :
    travel (newCells M a b c d) M.dev x y = dist x y := by
  have e := replace_pair h (tile_injective M m) (tile_injective M k) (tile_image M m)
    (tile_image M k) (side_image M m h.abc)
    ((M.faces.erase (M.tile {a,b,c})).erase (M.tile {a,d,b})) x y
  rw [restore_pair (M.tile_mem m) (M.tile_mem k),original_travel M.indexed] at e
  exact e.symm

end UltrametricPotentials.Moments.Flip
