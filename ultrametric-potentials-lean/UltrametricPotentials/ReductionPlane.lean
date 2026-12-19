import RealizedSelection

/-! Planar cells used in the local replacements. The point sets include their boundaries. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Reduce
open Intrinsic Perturb Vary
open scoped Classical
variable {a b c d x y : Plane} {t s : ℝ} {Y : Type*} [MetricSpace Y] {f g : Plane → Y}

def seg (a b : Plane) : Set Plane := {x | ∃ t ∈ Set.Icc (0:ℝ) 1, x = point a b t}
def tri (a b c : Plane) : Set Plane :=
  {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s+t ≤ 1 ∧ x = mix3 a b c s t}

theorem start (a b : Plane) : a ∈ seg a b := ⟨0,⟨le_rfl,zero_le_one⟩,(corner_start a b).symm⟩
theorem finish (a b : Plane) : b ∈ seg a b := ⟨1,⟨zero_le_one,le_rfl⟩,(corner_end a b).symm⟩
theorem rev (a b : Plane) (s : ℝ) : point a b s = point b a (1-s) := by
  apply Prod.ext <;> simp only [point,lin] <;> ring

theorem seg_swap (a b : Plane) : seg a b = seg b a := by
  have sub (a b : Plane) : seg a b ⊆ seg b a := by
    rintro _ ⟨s,h,rfl⟩
    exact ⟨_,rev_unit h,rev a b s⟩
  exact Set.Subset.antisymm (sub a b) (sub b a)

theorem seg_self (h : x ∈ seg a a) : x = a := by
  obtain ⟨s,_,rfl⟩ := h
  apply Prod.ext <;> simp only [point,lin] <;> ring

theorem seg_sub (hc : c ∈ seg a b) : seg a c ⊆ seg a b := by
  obtain ⟨s,hs,rfl⟩ := hc
  rintro _ ⟨t,ht,rfl⟩
  refine ⟨t*s,⟨mul_nonneg ht.1 hs.1,(mul_le_of_le_one_right ht.1 hs.2).trans ht.2⟩,?_⟩
  apply Prod.ext <;> simp only [point,lin] <;> ring

theorem seg_split (ht : t ∈ Set.Ioo (0:ℝ) 1) (h : x ∈ seg a b) :
    x ∈ seg a (point a b t) ∨ x ∈ seg (point a b t) b := by
  obtain ⟨s,hs,rfl⟩ := h
  rcases le_total s t with l|l
  · left
    have pos := ht.1
    refine ⟨s/t,⟨div_nonneg hs.1 ht.1.le,(div_le_one ht.1).mpr l⟩,?_⟩
    apply Prod.ext <;> simp only [point,lin] <;> field_simp <;> ring
  right
  have pos := sub_pos.mpr ht.2
  refine ⟨(s-t)/(1-t),⟨div_nonneg (by linarith) pos.le,(div_le_one pos).mpr (by linarith [hs.2])⟩,?_⟩
  apply Prod.ext <;> simp only [point,lin] <;> field_simp <;> ring

theorem rotate_tri (a b c : Plane) : tri b c a = tri a b c := by
  ext x
  constructor
  · rintro ⟨s,t,hs,ht,st,rfl⟩
    refine ⟨1-s-t,s,by linarith,hs,by linarith,?_⟩
    apply Prod.ext <;> simp only [mix3] <;> ring
  rintro ⟨s,t,hs,ht,st,rfl⟩
  refine ⟨t,1-s-t,ht,by linarith,by linarith,?_⟩
  apply Prod.ext <;> simp only [mix3] <;> ring

theorem swap_tri (a b c : Plane) : tri b a c = tri a b c := by
  ext x
  constructor <;> rintro ⟨s,t,hs,ht,st,rfl⟩ <;>
    refine ⟨1-s-t,t,by linarith,ht,by linarith,?_⟩ <;>
    apply Prod.ext <;> simp only [mix3] <;> ring

theorem edge₁ (a b c : Plane) : seg a b ⊆ tri a b c := by
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨s,0,hs.1,le_rfl,by simpa using hs.2,by simp [mix3,point,lin]⟩

theorem edge₂ (a b c : Plane) : seg b c ⊆ tri a b c := by
  rw [← rotate_tri a b c]; exact edge₁ _ _ _

theorem edge₃ (a b c : Plane) : seg c a ⊆ tri a b c := by
  rw [← rotate_tri a b c]; exact edge₂ _ _ _

theorem flat_tri (h : c ∈ seg a b) : tri a b c = seg a b := by
  refine Set.Subset.antisymm ?_ (edge₁ _ _ _)
  obtain ⟨u,hu,rfl⟩ := h
  rintro _ ⟨s,t,hs,ht,st,rfl⟩
  refine ⟨s+t*u,⟨add_nonneg hs (mul_nonneg ht hu.1),
    (add_le_add le_rfl (mul_le_of_le_one_right ht hu.2)).trans st⟩,?_⟩
  apply Prod.ext <;> simp only [mix3,point,lin] <;> ring

theorem sub_tri (h : c ∈ seg a b) (d : Plane) : tri a c d ⊆ tri a b d := by
  obtain ⟨u,hu,rfl⟩ := h
  rintro _ ⟨s,t,hs,ht,st,rfl⟩
  refine ⟨s*u,t,mul_nonneg hs hu.1,ht,(add_le_add (mul_le_of_le_one_right hs hu.2) le_rfl).trans st,?_⟩
  apply Prod.ext <;> simp only [mix3,point,lin] <;> ring

theorem cover_tri (ht : t ∈ Set.Ioo (0:ℝ) 1) (h : x ∈ tri a b d) :
    x ∈ tri a (point a b t) d ∨ x ∈ tri (point a b t) b d := by
  obtain ⟨s,r,hs,hr,sr,rfl⟩ := h
  by_cases k : s ≤ (1-r)*t
  · left
    have pos := ht.1
    refine ⟨s/t,r,div_nonneg hs pos.le,hr,(le_sub_iff_add_le.mp ((div_le_iff₀ pos).mpr k)),?_⟩
    apply Prod.ext <;> simp only [mix3,point,lin] <;> field_simp <;> ring
  right
  have pos := sub_pos.mpr ht.2
  refine ⟨(s-(1-r)*t)/(1-t),r,div_nonneg (by linarith) pos.le,hr,
    le_sub_iff_add_le.mp ((div_le_iff₀ pos).mpr (by linarith)),?_⟩
  apply Prod.ext <;> simp only [mix3,point,lin] <;> field_simp <;> ring

end UltrametricPotentials.Moments.Reduce
