import DiagonalReplacement

/-! The diameter condition puts the third point on the closed segment.
Only the first of the two opposite vertices must be strictly internal. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Reduce
open Intrinsic Perturb Vary
open scoped Classical
variable {a b c d x y : Plane} {t s : ℝ} {Y : Type*} [MetricSpace Y] {f g : Plane → Y}

theorem len_pos (ne : a ≠ b) : 0 < length a b := by
  apply Real.sqrt_pos.mpr
  exact lt_of_not_ge (fun h => ne (zero_dist h))

theorem line_param (ne : a ≠ b) (flat : area a b c = 0) :
    ∃ t : ℝ, c = point a b t := by
  unfold area Tight.orient at flat
  by_cases h : b.1 = a.1
  · have u : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr (fun e => ne (Prod.ext h e).symm)
    rw [h,sub_self,zero_mul,zero_sub,neg_eq_zero] at flat
    have l : c.1 = a.1 := sub_eq_zero.mp ((mul_eq_zero.mp flat).resolve_left u)
    refine ⟨(c.2-a.2)/(b.2-a.2),?_⟩
    apply Prod.ext <;> simp only [point,lin,h,l] <;> field_simp <;> ring
  have u := sub_ne_zero.mpr h
  refine ⟨(c.1-a.1)/(b.1-a.1),?_⟩
  apply Prod.ext <;> simp only [point,lin] <;> field_simp
  · ring
  linarith only [flat]

theorem diameter (ne : a ≠ b) (flat : area a b c = 0)
    (l : length b c ≤ length a b) (r : length c a ≤ length a b) : c ∈ seg a b := by
  obtain ⟨t,rfl⟩ := line_param ne flat
  have pos := len_pos ne
  refine ⟨t,⟨?_,?_⟩,rfl⟩
  · by_contra! u
    have h := segment_length a b (show t ≤ 1 by linarith)
    rw [corner_end,length_symmetric] at h
    nlinarith
  by_contra! u
  have h := segment_length a b (show 0 ≤ t by linarith)
  rw [corner_start,length_symmetric] at h
  nlinarith

theorem internal (h : c ∈ seg a b) (l : b ≠ c) (r : c ≠ a) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, c = point a b t := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨_,⟨lt_of_le_of_ne ht.1 (fun e => r (e ▸ corner_start a b)),
    lt_of_le_of_ne ht.2 (fun e => l (by rw [e,corner_end]))⟩,rfl⟩

theorem shorter (ht : t ∈ Set.Ioo (0:ℝ) 1) (ne : a ≠ b) (h : d ∈ seg a b) :
    length (point a b t) d < length a b := by
  obtain ⟨s,hs,rfl⟩ := h
  rcases le_total t s with u|u
  · rw [segment_length _ _ u]
    exact mul_lt_of_lt_one_left (len_pos ne) (by linarith [hs.2,ht.1])
  rw [length_symmetric,segment_length _ _ u]
  exact mul_lt_of_lt_one_left (len_pos ne) (by linarith [hs.1,ht.2])

theorem on_line (h : c ∈ seg a b) : area a b c = 0 := by
  obtain ⟨r,_,rfl⟩ := h
  exact collinear _ _ _

theorem flat_drop (hc : c ∈ seg a b) (hd : d ∈ seg a b) :
    charge a b c + charge a d b - (charge d c a + charge d b c) =
      2 * (length a b - length c d) := by
  have u : area a d b = 0 := by rw [flipRight,on_line hd,neg_zero]
  have z := on_line hc
  obtain ⟨s,_,e⟩ := hc
  have v := flip_areas a b d s
  rw [← e,u,mul_zero,mul_zero] at v
  simp only [charge,z,u,v.1,v.2,if_true]
  rw [length_symmetric d c,length_symmetric a d,length_symmetric b c,length_symmetric d b,length_symmetric b a]
  ring

theorem positive_drop (hc : c ∈ seg a b) (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (e : c = point a b t) (u : 0 < area a d b) :
    charge a b c + charge a d b - (charge d c a + charge d b c) = 2 * length a b := by
  have v := flip_areas a b d t
  rw [← e] at v
  have l : 0 < area d c a := v.1.symm ▸ mul_pos ht.1 u
  have r : 0 < area d b c := v.2.symm ▸ mul_pos (sub_pos.mpr ht.2) u
  simp only [charge,on_line hc,if_true,if_neg u.ne',if_neg l.ne',if_neg r.ne']
  rw [length_symmetric c a,length_symmetric b c]
  linarith only [len_split hc]


end UltrametricPotentials.Moments.Reduce

namespace UltrametricPotentials.Moments.Reduce
open Perturb
variable {α : Type} {a b c d : α} {L R B C : Arm α} {p : α → Plane} {t : ℝ}

theorem flip_drop (ne : p a ≠ p b) (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (e : p c = point (p a) (p b) t) (valid : 0 ≤ area (p a) (p d) (p b))
    (long : area (p a) (p d) (p b) = 0 →
      length (p a) (p d) ≤ length (p a) (p b) ∧ length (p d) (p b) ≤ length (p a) (p b)) :
    mass p (focus d c a (.fork R b B) C L) < mass p (focus a b c (.fork L d R) B C) := by
  have hc : p c ∈ seg (p a) (p b) := ⟨t,⟨ht.1.le,ht.2.le⟩,e⟩
  rw [focus_mass,focus_mass,cost,cost]
  rcases valid.eq_or_lt with z|u
  · obtain ⟨l,r⟩ := long z.symm
    have hd : p d ∈ seg (p a) (p b) :=
      diameter ne (by rw [flipRight,← z,neg_zero])
        (by rwa [length_symmetric]) (by rwa [length_symmetric])
    have less := shorter ht ne hd
    rw [← e] at less
    linarith only [flat_drop hc hd,less]
  linarith only [positive_drop hc ht e u,len_pos ne]

end UltrametricPotentials.Moments.Reduce
