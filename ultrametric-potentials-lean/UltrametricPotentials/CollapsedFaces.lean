import ZeroEdges
/-! Reduction of the boundary case and the combined induction step.
The reference map w certifies all lower bounds simultaneously. -/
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

omit [MetricSpace Y] in
theorem boundary_slack (data : Data w v u) (ne : p a ≠ p b)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (e : p c = point (p a) (p b) t)
    (h : Solves p 1 (Ends p w) (focus a b c .side B C)) :
    u a b < length (p a) (p b) := by
  obtain ⟨_,_,_,l,r⟩ := focus_iff.mp h
  refine (data.ultra a b c).trans_lt (max_lt ?_ ?_)
  · rw [data.symm a c]
    apply (data.bound _ _).trans_lt
    apply (side_bound r).trans_lt
    rw [e]
    exact shorter ht ne (start _ _)
  rw [data.symm c b]
  apply (data.bound _ _).trans_lt
  apply (side_bound l).trans_lt
  rw [e,length_symmetric (p b)]
  exact shorter ht ne (finish _ _)

theorem boundary_join (anc : Anchors p v Q) (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (e : p c = point (p a) (p b) t) (free : ∀ f, Ends p v a b f → Q a b f)
    (l : Solves p k Q ⟨b,c,B,.side⟩) (r : Solves p k Q ⟨c,a,C,.side⟩) :
    Solves p k Q (focus a b c .side B C) := by
  obtain ⟨f,hf,_⟩ := l
  obtain ⟨g,hg,_⟩ := r
  have s : Short k (seg (p a) (p c)) g := by rw [seg_swap]; exact hg.short
  have u : Short k (seg (p c) (p b)) f := by rw [seg_swap]; exact hf.short
  have i := hf.ends anc
  have j := hg.ends anc
  have same := j.1.trans i.2.symm
  have ex : ∃ q, Short k (seg (p a) (p b)) q ∧ Set.EqOn q g (seg (p a) (p c)) ∧
      Set.EqOn q f (seg (p c) (p b)) := by
    rw [e] at s u same ⊢
    exact paste_seg ht s u same
  obtain ⟨q,w,x,y⟩ := ex
  have h : Ends p v a b q := ⟨(x (start _ _)).trans j.2,(y (finish _ _)).trans i.1⟩
  rw [focus_iff,flat_tri (show p c ∈ seg (p a) (p b) from ⟨_,⟨ht.1.le,ht.2.le⟩,e⟩)]
  exact ⟨q,w,add_side w (free q h),hf.change (by rwa [seg_swap]),hg.change (by rwa [seg_swap])⟩

theorem reduce_boundary (data : Data w v u) (ne : p a ≠ p b)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (e : p c = point (p a) (p b) t)
    (ok : Valid p (focus a b c .side B C))
    (h : Solves p 1 (Ends p w) (focus a b c .side B C))
    (ih : Smaller p w k (TightRule p v u P) (focus a b c .side B C).size) :
    Solves p k (TightRule p v u P) (focus a b c .side B C) := by
  have slack := boundary_slack data ne ht e h
  obtain ⟨_,_,_,l,r⟩ := focus_iff.mp h
  obtain ⟨_,_,i,j⟩ := focus_valid.mp ok
  exact boundary_join (tight_anchor p v u P) ht e
    (fun _ m => ⟨m,fun _ eq => (slack.ne eq.symm).elim⟩)
    (ih _ (by simp only [focus,Disk.size,Arm.size]; omega) ⟨i,trivial⟩ (close_arm l))
    (ih _ (by simp only [focus,Disk.size,Arm.size]; omega) ⟨j,trivial⟩ (close_arm r))

/-- Either a positive presentation is reached at the same size, or
strictly smaller cases supply the requested map on the original disk. -/
theorem reduction_step [Finite α] (data : Data w v u) (ok : Valid p S)
    (h : Solves p 1 (Ends p w) S) (ih : Smaller p w k (TightRule p v u P) S.size) :
    (∃ T, Route p S T ∧ Positive p T ∧ Solves p 1 (Ends p w) T) ∨
      Solves p k (TightRule p v u P) S := by
  obtain ⟨T,r,o,size,stop⟩ := finite_reduction ok
  have g := r.preserve.mp h
  rw [← size] at ih
  cases stop with
  | positive pos => exact .inl ⟨_,r,pos,g⟩
  | zero z => exact .inr (r.preserve.mpr (reduce_zero data z o g ih))
  | boundary ne ht e => exact .inr (r.preserve.mpr (reduce_boundary data ne ht e o g ih))

/-- Eliminate the degeneracy branch of induction. A size-zero disk is a segment
or a point and is included among the positive cases by vacuity. -/
theorem section_5_1_reduction [Finite α] (data : Data w v u) (ok : Valid p S)
    (h : Solves p 1 (Ends p w) S)
    (pos : ∀ T : Disk α, T.size ≤ S.size → Positive p T → Solves p 1 (Ends p w) T →
      Solves p k (TightRule p v u P) T) :
    Solves p k (TightRule p v u P) S := by
  induction S using WellFounded.induction (measure Disk.size).wf with
  | h S ih =>
    have smaller : Smaller p w k (TightRule p v u P) S.size :=
      fun T lt v m => ih T lt v m (fun U le => pos U (le.trans lt.le))
    rcases reduction_step data ok h smaller with ⟨T,r,good,f⟩|res
    · exact r.preserve.mpr (pos _ r.size.le good f)
    exact res


end UltrametricPotentials.Moments.Reduce
