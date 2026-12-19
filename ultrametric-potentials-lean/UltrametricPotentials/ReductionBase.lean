import RenumberDisk
/-! The segment and point base cases. The path operation may in particular
be ordinary linear interpolation in a convex target with norm distance. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Reduce
open Intrinsic Perturb Vary
open scoped Classical
variable {α : Type} {Y : Type*} [MetricSpace Y] {p : α → Plane} {a b c d : α}
  {k t : ℝ} {f g : Plane → Y}
variable {A B C L R : Arm α} {S : Disk α} {Q : Rule α Y}
variable {X : Type*} [MetricSpace X] {w : α → X} {v : α → Y}
  {u : α → α → ℝ} {P : Y → Y → ℝ → Y → Prop}

structure Interpolation (Y : Type*) [MetricSpace Y] where
  path : Y → Y → ℝ → Y
  start : ∀ a b, path a b 0 = a
  finish : ∀ a b, path a b 1 = b
  reverse : ∀ a b, ∀ t ∈ Set.Icc (0:ℝ) 1, path a b (1-t) = path b a t
  speed : ∀ a b, ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, s ≤ t →
    dist (path a b s) (path a b t) ≤ (t-s)*dist a b

def Interpolation.test (J : Interpolation Y) (a b : Y) (t : ℝ) (y : Y) := y = J.path a b t

theorem parameter (x y : Plane) (ne : x ≠ y) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    length x (point x y s) / length x y = s := by
  have u := segment_length x y hs.1
  rw [corner_start,sub_zero] at u
  exact (div_eq_iff (len_pos ne).ne').mpr u

theorem interpolate_side (J : Interpolation Y) (ne : p a ≠ p b)
    (span : dist (v a) (v b) ≤ k * length (p a) (p b)) :
    ∃ f, Short k (seg (p a) (p b)) f ∧ TightRule p v u J.test a b f ∧
      TightRule p v u J.test b a f := by
  let f := fun z => J.path (v a) (v b) (length (p a) z / length (p a) (p b))
  have along' (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      f (point (p a) (p b) s) = J.path (v a) (v b) s := by
    simp only [f,parameter _ _ ne hs]
  have speed (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
      (le : s ≤ t) :
      dist (f (point (p a) (p b) s)) (f (point (p a) (p b) t)) ≤
        k * length (point (p a) (p b) s) (point (p a) (p b) t) := by
    rw [along' s hs,along' t ht,segment_length _ _ le]
    exact (J.speed _ _ _ hs _ ht le).trans
      ((mul_le_mul_of_nonneg_left span (sub_nonneg.mpr le)).trans_eq (by ring))
  have l := along' 0 ⟨le_rfl,zero_le_one⟩
  have r := along' 1 ⟨zero_le_one,le_rfl⟩
  rw [corner_start,J.start] at l
  rw [corner_end,J.finish] at r
  refine ⟨f,?_,⟨⟨l,r⟩,fun _ _ => along'⟩,⟨⟨r,l⟩,?_⟩⟩
  · rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
    rcases le_total s t with le|le
    · exact speed _ hs _ ht le
    rw [dist_comm,length_symmetric]
    exact speed _ ht _ hs le
  intro _ _ t ht
  unfold Interpolation.test
  rw [rev,along' _ (rev_unit ht),J.reverse _ _ _ ht]

theorem segment_base (J : Interpolation Y) (data : Data w v u) (hk : 0 ≤ k)
    (span : ∀ a b, dist (v a) (v b) ≤ k * u a b)
    (h : Solves p 1 (Ends p w) ⟨a,b,.side,.side⟩) :
    Solves p k (TightRule p v u J.test) ⟨a,b,.side,.side⟩ := by
  obtain ⟨f,g,_⟩ := h
  by_cases e : p a = p b
  · have m := g.ends (ends_anchor p w)
    have eq := data.identify a b (m.1.symm.trans ((congrArg f e).trans m.2))
    have short (x y : Plane) : Short k (seg x y) (fun _ => v a) := by
      intro x _ y _
      rw [dist_self]
      exact mul_nonneg hk (Real.sqrt_nonneg _)
    exact ⟨_,add_side (short _ _) ⟨⟨rfl,eq⟩,fun ne => (ne e).elim⟩,
      add_side (short _ _) ⟨⟨eq,rfl⟩,fun ne => (ne e.symm).elim⟩⟩
  have bound := (span a b).trans (mul_le_mul_of_nonneg_left
    ((data.bound a b).trans (side_bound g)) hk)
  obtain ⟨q,s,l,r⟩ := interpolate_side (u:=u) J e bound
  exact ⟨q,add_side s l,add_side (by rw [seg_swap]; exact s) r⟩

theorem empty_disk (J : Interpolation Y) (data : Data w v u) (hk : 0 ≤ k)
    (span : ∀ a b, dist (v a) (v b) ≤ k * u a b) (size : S.size = 0)
    (h : Solves p 1 (Ends p w) S) : Solves p k (TightRule p v u J.test) S := by
  obtain ⟨a,b,L,R⟩ := S
  cases L <;> cases R <;> simp [Disk.size,Arm.size] at size
  exact segment_base J data hk span h


end UltrametricPotentials.Moments.Reduce
