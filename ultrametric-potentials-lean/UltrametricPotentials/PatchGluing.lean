import ReductionPlane
/-! Short maps on the two halves glue across CD, also when the whole patch is flat. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Reduce
open Intrinsic Perturb Vary
open scoped Classical
variable {a b c d x y : Plane} {t s : ℝ} {Y : Type*} [MetricSpace Y] {f g : Plane → Y}

theorem balance {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ r ∈ Set.Icc (0:ℝ) 1, (1-r)*u = r*v := by
  rcases (add_nonneg hu hv).eq_or_lt with e|p
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith⟩
  exact ⟨u/(u+v),⟨div_nonneg hu p.le,(div_le_one p).mpr (by linarith)⟩,by field_simp; ring⟩

theorem crossing (ht : t ∈ Set.Ioo (0:ℝ) 1) (hx : x ∈ tri a (point a b t) d)
    (hy : y ∈ tri (point a b t) b d) :
    ∃ z ∈ seg (point a b t) d, z ∈ seg x y := by
  obtain ⟨s,r,hs,hr,sr,rfl⟩ := hx
  obtain ⟨q,v,hq,hv,qv,rfl⟩ := hy
  obtain ⟨u,hu,e⟩ := balance (mul_nonneg (by linarith : 0 ≤ 1-s-r) ht.1.le)
    (mul_nonneg hq (sub_nonneg.mpr ht.2.le))
  refine ⟨_,⟨(1-u)*r+u*v,⟨blend hu hr hv,?_⟩,rfl⟩,u,hu,?_⟩
  · nlinarith [hu.1,hu.2,mul_nonneg (sub_nonneg.mpr hu.2) (by linarith : 0 ≤ 1-r),
      mul_nonneg hu.1 (by linarith : 0 ≤ 1-v)]
  apply Prod.ext
  · simp only [point,lin,mix3]
    linarith only [congrArg (fun z => (a.1-b.1)*z) e]
  simp only [point,lin,mix3]
  linarith only [congrArg (fun z => (a.2-b.2)*z) e]

theorem len_split (h : c ∈ seg a b) : length a c + length c b = length a b := by
  obtain ⟨s,hs,rfl⟩ := h
  have x := segment_length a b hs.1
  have y := segment_length a b hs.2
  rw [corner_start] at x
  rw [corner_end] at y
  linarith only [x,y]

theorem len_zero (a : Plane) : length a a = 0 := by simp [length,distSq]

variable {k : ℝ} {S T U V : Set Plane}
def Short (k : ℝ) (S : Set Plane) (f : Plane → Y) :=
  ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ k * length x y

theorem Short.sub (hf : Short k S f) (h : T ⊆ S) : Short k T f :=
  fun _ hx _ hy => hf _ (h hx) _ (h hy)

theorem Short.change (hf : Short k S f) (e : Set.EqOn f g S) : Short k S g := by
  intro x hx y hy
  rw [← e hx,← e hy]
  exact hf x hx y hy

theorem Short.paste (hf : Short k S f) (hg : Short k T g) (cross : ∀ x ∈ S, ∀ y ∈ T,
    ∃ z ∈ S ∩ T, z ∈ seg x y ∧ f z = g z) (cover : U ⊆ S ∪ T) :
    ∃ h, Short k U h ∧ Set.EqOn h f S ∧ Set.EqOn h g T := by
  have bound (x) (hx : x ∈ S) (y) (hy : y ∈ T) : dist (f x) (g y) ≤ k * length x y := by
    obtain ⟨z,hz,h,e⟩ := cross _ hx _ hy
    have l := hf x hx z hz.1
    rw [e] at l
    apply (dist_triangle _ (g z) _).trans
    exact (add_le_add l (hg z hz.2 y hy)).trans_eq (by rw [← mul_add,len_split h])
  let h := fun x => if x ∈ S then f x else g x
  have l : Set.EqOn h f S := fun _ hx => if_pos hx
  have r : Set.EqOn h g T := by
    intro x hx
    by_cases u : x ∈ S
    · have e := bound x u x hx
      rw [len_zero,mul_zero] at e
      exact (l u).trans (dist_eq_zero.mp (le_antisymm e dist_nonneg))
    exact if_neg u
  refine ⟨h,?_,l,r⟩
  intro x hx y hy
  rcases cover hx with i|i <;> rcases cover hy with j|j
  · rw [l i,l j]; exact hf _ i _ j
  · rw [l i,r j]; exact bound _ i _ j
  · rw [r i,l j,dist_comm,length_symmetric]; exact bound _ j _ i
  rw [r i,r j]; exact hg _ i _ j

theorem paste_tri (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (hf : Short k (tri a (point a b t) d) f) (hg : Short k (tri (point a b t) b d) g)
    (agree : Set.EqOn f g (seg (point a b t) d)) :
    ∃ h, Short k (tri a b d) h ∧ Set.EqOn h f (tri a (point a b t) d) ∧
      Set.EqOn h g (tri (point a b t) b d) := by
  refine hf.paste hg ?_ (fun _ hx => cover_tri ht hx)
  intro x hx y hy
  obtain ⟨z,hz,h⟩ := crossing ht hx hy
  exact ⟨z,⟨edge₂ _ _ _ hz,edge₃ _ _ _ (by rwa [seg_swap])⟩,h,agree hz⟩

theorem paste_seg (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (hf : Short k (seg a (point a b t)) f) (hg : Short k (seg (point a b t) b) g)
    (agree : f (point a b t) = g (point a b t)) :
    ∃ h, Short k (seg a b) h ∧ Set.EqOn h f (seg a (point a b t)) ∧
      Set.EqOn h g (seg (point a b t) b) := by
  refine hf.paste hg ?_ (fun _ hx => seg_split ht hx)
  intro x hx y hy
  obtain ⟨z,hz,h⟩ := crossing (d:=point a b t) ht (edge₁ _ _ _ hx) (edge₁ _ _ _ hy)
  rw [seg_self hz] at h
  exact ⟨_,⟨finish _ _,start _ _⟩,h,agree⟩

end UltrametricPotentials.Moments.Reduce
