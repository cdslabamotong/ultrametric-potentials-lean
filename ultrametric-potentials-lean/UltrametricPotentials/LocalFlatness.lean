import ChordSweep

/-!
# From flat charts to the metric development facts

Only continuity at the marked corners is needed. At every other point a
ball must develop isometrically. Its image need not be open. This formulation
permits boundary half-disks and overlapping sheets.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Intrinsic
open Set

variable {X : Type*} [MetricSpace X] {C : Finset X} {v : X → Plane}

structure FlatCharts (v : X → Plane) (C : Finset X) : Prop where
  continuous : Continuous v
  chart : ∀ z, z ∉ C → ∃ r : ℝ, 0 < r ∧ ∀ p q, dist p z < r → dist q z < r →
    Straight v p q

/-- A nonnegative function vanishing at both endpoints has an interior maximum. -/
theorem interior_max {f : ℝ → ℝ} (cf : ContinuousOn f (Icc (0:ℝ) 1))
    (h0 : f 0 = 0) (h1 : f 1 = 0) (nn : ∀ t, 0 ≤ f t) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, f u ≤ f t := by
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,le_rfl,zero_le_one⟩ cf
  by_cases h : t = 0 ∨ t = 1
  · have e : f t = 0 := h.elim (fun he => he ▸ h0) (fun he => he ▸ h1)
    exact ⟨1/2,⟨by norm_num,by norm_num⟩,fun u hu => (show f u ≤ f t from hm hu).trans
      (e.le.trans (nn _))⟩
  · exact ⟨t,⟨lt_of_le_of_ne ht.1 (fun he => h (.inl he.symm)),
      lt_of_le_of_ne ht.2 (fun he => h (.inr he))⟩,fun _ hu => hm hu⟩

def chord (a b : Plane) (t : ℝ) := lin (1-t) t a b

/-- At a local maximum of the deviation from the affine chord, a straight
subsegment must have the same speed as the full affine chord. -/
theorem max_rigidity {a b l m r : Plane} {t h d : ℝ} (hp : 0 < h)
    (hl : distSq m l = (h*d)^2) (hr : distSq m r = (h*d)^2)
    (he : distSq l r = (2*h*d)^2)
    (low : distSq l (chord a b (t-h)) ≤ distSq m (chord a b t))
    (high : distSq r (chord a b (t+h)) ≤ distSq m (chord a b t)) :
    distSq a b = d^2 := by
  have mid : m = lin (1/2) (1/2) l r := by
    apply zero_dist
    have e := chord_identity l r m (1/2)
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num,hl,hr,he] at e
    linarith only [e]
  rw [mid] at low high
  have eq : rel (chord a b (t-h)) l = rel (chord a b (t+h)) r := by
    apply zero_dist
    simp only [distSq,chord,lin,rel] at low high ⊢
    linarith only [low,high]
  have ex := congrArg Prod.fst eq
  have ey := congrArg Prod.snd eq
  simp only [rel,chord,lin] at ex ey
  have h₁ : l.1-r.1 = 2*h*(a.1-b.1) := by linarith only [ex]
  have h₂ : l.2-r.2 = 2*h*(a.2-b.2) := by linarith only [ey]
  rw [distSq,h₁,h₂] at he
  apply mul_left_cancel₀ (sq_pos_of_pos (mul_pos (by norm_num : (0:ℝ)<2) hp)).ne'
  unfold distSq
  linarith only [he]

theorem FlatCharts.bend (charts : FlatCharts v C) (F : CAT X)
    (a b : X) (bad : ¬ Straight v a b) : ∃ c ∈ C, Between a c b := by
  have ne : a ≠ b := by
    intro eq
    apply bad
    simp [Straight,eq,distSq]
  let p := F.seg a b
  let f (t : ℝ) := distSq (v (p t)) (chord (v a) (v b) t)
  have cf : ContinuousOn f (Icc (0:ℝ) 1) := by
    have cp : ContinuousOn (fun t => v (p t)) (Icc (0:ℝ) 1) :=
      charts.continuous.comp_continuousOn (F.continuous_seg a b)
    have line (x y : ℝ) : ContinuousOn (fun t => (1-t)*x + t*y) (Icc (0:ℝ) 1) :=
      ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
        (continuousOn_id.mul continuousOn_const)
    exact ((cp.fst.sub (line _ _)).pow 2).add ((cp.snd.sub (line _ _)).pow 2)
  obtain ⟨t,ht,hm⟩ := interior_max cf
    (by simp [f,p,F.start,chord,lin,distSq]) (by simp [f,p,F.stop,chord,lin,distSq])
    (fun _ => distSq_nonneg _ _)
  have tu : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have dp := dist_pos.mpr ne
  have dl : dist a (p t) = t*dist a b := F.left a b tu
  have dr : dist (p t) b = (1-t)*dist a b := F.right a b tu
  by_cases member : p t ∈ C
  · exact ⟨p t,member,(dist_pos.mp ((mul_pos ht.1 dp).trans_eq dl.symm)).symm,
      dist_pos.mp ((mul_pos (sub_pos.mpr ht.2) dp).trans_eq dr.symm),by linarith only [dl,dr]⟩
  obtain ⟨r,rp,local_eq⟩ := charts.chart (p t) member
  obtain ⟨h,hp,hs⟩ := exists_between (lt_min ht.1 (lt_min (sub_pos.mpr ht.2) (div_pos rp dp)))
  obtain ⟨hs₁,hs₂,hs₃⟩ := (show h < t ∧ h < 1-t ∧ h < r/dist a b from by
    simpa only [lt_min_iff] using hs)
  have tl : t-h ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith [ht.2]⟩
  have tr : t+h ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith⟩
  have el : dist (p (t-h)) (p t) = h*dist a b := by
    rw [F.speed a b _ _ tl tu,show t-h-t = -h by ring,abs_neg,abs_of_pos hp]
  have er : dist (p (t+h)) (p t) = h*dist a b := by
    rw [F.speed a b _ _ tr tu,add_sub_cancel_left,abs_of_pos hp]
  have both : dist (p (t-h)) (p (t+h)) = 2*h*dist a b := by
    rw [F.speed a b _ _ tl tr,show t-h-(t+h) = -(2*h) by ring,
      abs_neg,abs_of_pos (by linarith : 0 < 2*h)]
  have left := el.trans_lt ((lt_div_iff₀ dp).mp hs₃)
  have right := er.trans_lt ((lt_div_iff₀ dp).mp hs₃)
  have self : dist (p t) (p t) < r := by simpa using rp
  exfalso
  apply bad
  refine max_rigidity (l := v (p (t-h))) (m := v (p t)) (r := v (p (t+h))) (t := t) hp ?_ ?_ ?_ (hm _ tl) (hm _ tr)
  · exact (local_eq _ _ self left).trans (congrArg (fun x : ℝ => x^2)
      ((dist_comm _ _).trans el))
  · exact (local_eq _ _ self right).trans (congrArg (fun x : ℝ => x^2)
      ((dist_comm _ _).trans er))
  · exact (local_eq _ _ left right).trans (congrArg (fun x : ℝ => x^2) both)

end UltrametricPotentials.Intrinsic
