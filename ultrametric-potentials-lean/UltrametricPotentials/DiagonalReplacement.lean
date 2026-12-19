import DiskArms

/-! Replace AB by CD. Every outer trace test survives in both directions.
No strictness or general position is required of the opposite vertex D. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Reduce
open Intrinsic Perturb Vary
open scoped Classical
variable {α : Type} {Y : Type*} [MetricSpace Y] {p : α → Plane} {a b c d : α}
  {k t : ℝ} {f g : Plane → Y}
variable {A B C L R : Arm α} {S : Disk α} {Q : Rule α Y}

theorem tri_rev (x y z : Plane) : tri z y x = tri x y z := by
  rw [swap_tri,rotate_tri]

theorem old_patch (h : p c ∈ seg (p a) (p b)) :
    Solves p k Q (focus a b c (.fork L d R) B C) ↔
    ∃ f, Short k (tri (p a) (p b) (p d)) f ∧ Fits p k Q L a d f ∧
      Fits p k Q R d b f ∧ Fits p k Q B b c f ∧ Fits p k Q C c a f := by
  rw [focus_iff,flat_tri h]
  have u : tri (p a) (p d) (p b) = tri (p a) (p b) (p d) := by
    rw [← rotate_tri (p a) (p d) (p b),swap_tri,rotate_tri]
  simp only [Fits,u]
  constructor
  · rintro ⟨g,_,⟨f,s,e,l,r⟩,i,j⟩
    have h' : p c ∈ seg (p b) (p a) := by rwa [seg_swap]
    exact ⟨f,s,l,r,i.change (e.symm.mono (by rw [seg_swap (p a) (p b)]; exact seg_sub h')),
      j.change (e.symm.mono (by rw [seg_swap (p c)]; exact seg_sub h))⟩
  rintro ⟨f,s,l,r,i,j⟩
  exact ⟨f,s.sub (edge₁ _ _ _),⟨f,s,Set.eqOn_refl _ _,l,r⟩,i,j⟩

theorem new_patch (ht : t ∈ Set.Ioo (0:ℝ) 1) (e : p c = point (p a) (p b) t) :
    Solves p k Q (focus d c a (.fork R b B) C L) ↔
    ∃ f, Short k (tri (p a) (p b) (p d)) f ∧ Fits p k Q L a d f ∧
      Fits p k Q R d b f ∧ Fits p k Q B b c f ∧ Fits p k Q C c a f := by
  simp only [focus_iff,Fits,tri_rev (p a) (p c) (p d),tri_rev (p c) (p b) (p d)]
  constructor
  · rintro ⟨g,s,⟨q,u,v,r,i⟩,j,l⟩
    have glued : ∃ f, Short k (tri (p a) (p b) (p d)) f ∧
        Set.EqOn f g (tri (p a) (p c) (p d)) ∧ Set.EqOn f q (tri (p c) (p b) (p d)) := by
      rw [seg_swap] at v
      rw [e] at s u v ⊢
      exact paste_tri ht s u v
    obtain ⟨f,w,gl,gr⟩ := glued
    exact ⟨f,w,l.change (gl.mono (by rw [seg_swap]; exact edge₃ _ _ _)),
      r.change (gr.mono (by rw [seg_swap]; exact edge₂ _ _ _)),
      i.change (gr.mono (by rw [seg_swap]; exact edge₁ _ _ _)),
      j.change (gl.mono (by rw [seg_swap]; exact edge₁ _ _ _))⟩
  rintro ⟨f,s,l,r,i,j⟩
  have h : p c ∈ seg (p a) (p b) := ⟨_,⟨ht.1.le,ht.2.le⟩,e⟩
  have h' : p c ∈ seg (p b) (p a) := by rwa [seg_swap]
  refine ⟨f,s.sub (sub_tri h _),⟨f,s.sub ?_,Set.eqOn_refl _ _,r,i⟩,j,l⟩
  rw [swap_tri (p b) (p c),swap_tri (p b) (p a)]
  exact sub_tri h' _

theorem flip_iff (ht : t ∈ Set.Ioo (0:ℝ) 1) (e : p c = point (p a) (p b) t) :
    Solves p k Q (focus a b c (.fork L d R) B C) ↔
    Solves p k Q (focus d c a (.fork R b B) C L) :=
  (old_patch ⟨_,⟨ht.1.le,ht.2.le⟩,e⟩).trans (new_patch ht e).symm

theorem flip_areas (x y z : Plane) (t : ℝ) :
    area z (point x y t) x = t * area x z y ∧
    area z y (point x y t) = (1-t) * area x z y := by
  constructor <;> simp only [area,Tight.orient,point,lin] <;> ring

theorem flip_valid (ht : t ∈ Set.Ioo (0:ℝ) 1) (e : p c = point (p a) (p b) t)
    (h : Valid p (focus a b c (.fork L d R) B C)) :
    Valid p (focus d c a (.fork R b B) C L) := by
  rw [focus_valid,All] at h ⊢
  obtain ⟨_,⟨u,l,r⟩,i,j⟩ := h
  refine ⟨?_,⟨?_,r,i⟩,j,l⟩
  · rw [e,(flip_areas _ _ _ _).1]; exact mul_nonneg ht.1.le u
  rw [e,(flip_areas _ _ _ _).2]; exact mul_nonneg (sub_nonneg.mpr ht.2.le) u

theorem flip_size : (focus d c a (.fork R b B) C L).size =
    (focus a b c (.fork L d R) B C).size := by
  simp only [Disk.size,focus,Arm.size]
  omega

end UltrametricPotentials.Moments.Reduce
