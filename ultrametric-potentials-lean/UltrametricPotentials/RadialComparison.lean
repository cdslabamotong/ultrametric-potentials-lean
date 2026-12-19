import IntrinsicCAT

/-!
# Strict comparison after a common radial contraction

An edge budget is its developed squared length plus the two weighted
radius deficits. At active endpoints these extra terms vanish. The middle
deficit cancels exactly in the subdivision formula.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Intrinsic
open Set

variable {X Y : Type*} [MetricSpace Y] {A : Finset X}
  {G : CAT Y} {y : Y} {g : X → Y} {v : X → Plane}
  {ray : X → Prop} {link : X → X → Prop} {a b c : X} {s t R S : ℝ}

def budget (v : X → Plane) (g : X → Y) (y : Y) (a b : X) (R S : ℝ) : ℝ :=
  distSq (v a) (v b) + (R-1)*(sq (v a) - dist y (g a)^2) +
    (S-1)*(sq (v b) - dist y (g b)^2)

theorem budget_split (e : Inside v a b c s t) (g : X → Y) (y : Y) (R S : ℝ) :
    s*budget v g y a c (s+t*R) (1/(s+t)) + t*budget v g y c b (1/(s+t)) (s*S+t)
    + (1-(s+t))*(dist y (g c)^2 - s*dist y (g a)^2 - t*dist y (g b)^2) =
    s*t*budget v g y a b R S := by
  have he := mul_div_cancel₀ (1:ℝ) (add_pos e.1 e.2.1).ne'
  have h := congrArg (fun x : ℝ => x * (sq (v c) - dist y (g c)^2)) he
  dsimp only at h
  unfold budget
  rw [e.2.2.2] at h ⊢
  simp only [sq, dot, distSq, lin] at h ⊢
  linarith only [h]

def Better (G : CAT Y) (v : X → Plane) (g : X → Y) (y : Y)
    (a b : X) (R S : ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
    dist (G.seg y (g a) d) (G.seg y (g b) d)^2 < d^2 * budget v g y a b R S

theorem Better.shrink (h : Better G v g y a b R S) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ r, 0 < r → r ≤ d →
      dist (G.seg y (g a) r) (G.seg y (g b) r)^2 < r^2 * budget v g y a b R S := by
  obtain ⟨d,hd,hu,lt⟩ := h
  refine ⟨d,hd,hu,?_⟩
  intro r hr le
  have hp := div_pos hr hd
  have ht : r/d ∈ Icc (0:ℝ) 1 := ⟨hp.le,(div_le_iff₀ hd).mpr (by simpa using le)⟩
  have hc := G.contract y (G.seg y (g a) d) (G.seg y (g b) d) ht
  rw [G.nested _ _ ⟨hd.le,hu⟩ ht, G.nested _ _ ⟨hd.le,hu⟩ ht, mul_div_cancel₀ _ hd.ne'] at hc
  refine hc.trans_lt ((mul_lt_mul_of_pos_left lt (sq_pos_of_pos hp)).trans_eq ?_)
  rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hd.ne']

theorem Better.combine (e : Inside v a b c s t)
    (h₁ : Better G v g y a c (s+t*R) (1/(s+t)))
    (h₂ : Better G v g y c b (1/(s+t)) (s*S+t)) :
    Better G v g y a b R S := by
  obtain ⟨p,hp,hpu,pair₁⟩ := h₁.shrink
  obtain ⟨q,hq,_,pair₂⟩ := h₂.shrink
  let r := min p q
  have hr : 0 < r := lt_min hp hq
  have hr' : r ≤ 1 := (min_le_left _ _).trans hpu
  have hs := e.1
  have ht := e.2.1
  have hh := add_pos hs ht
  have unit : s+t ∈ Icc (0:ℝ) 1 := ⟨hh.le,e.2.2.1.le⟩
  refine ⟨r*(s+t),mul_pos hr hh,(mul_le_of_le_one_right hr.le unit.2).trans hr',?_⟩
  have hA := G.shorten y (g a) (g c) ⟨hr.le,hr'⟩ unit
  have hB := G.shorten y (g b) (g c) ⟨hr.le,hr'⟩ unit
  have l₁ := pair₁ r hr (min_le_left _ _)
  have l₂ := pair₂ r hr (min_le_right _ _)
  rw [dist_comm] at l₂
  have hA' := mul_lt_mul_of_pos_left (hA.trans_lt
    (add_lt_add_right (mul_lt_mul_of_pos_left l₁ hh) _)) hs
  have hB' := mul_lt_mul_of_pos_left (hB.trans_lt
    (add_lt_add_right (mul_lt_mul_of_pos_left l₂ hh) _)) ht
  apply lt_of_mul_lt_mul_left _ (mul_pos hs ht).le
  refine (via_point _ _ (G.seg y (g c) r) hs ht).trans_lt ?_
  refine (mul_lt_mul_of_pos_left (add_lt_add hA' hB') hh).trans_eq ?_
  have eq := budget_split e g y R S
  linarith only [congrArg (fun w => (s+t)^2 * r^2 * w) eq]

theorem better_supported (G : CAT Y) (rad : Radial A v ray link)
    (radii : ∀ i, ray i → dist y (g i)^2 ≤ sq (v i))
    (short : ∀ i j, ray i → ray j → i ≠ j → link i j →
      dist (g i) (g j)^2 < distSq (v i) (v j))
    (ha : ray a) (hb : ray b) (hne : a ≠ b) (h : Support ray v a b R S) :
    Better G v g y a b R S := by
  refine radial_induction rad (Better G v g y) ?_ ?_ ha hb hne h
  · intro i j r u hi hj ne l hr hu
    refine ⟨1,zero_lt_one,le_rfl,?_⟩
    rw [G.stop,G.stop,one_pow,one_mul]
    unfold budget
    exact (short i j hi hj ne l).trans_le
      ((le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hr)
        (sub_nonneg.mpr (radii i hi)))).trans (le_add_of_nonneg_right
        (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (radii j hj)))))
  · exact fun _ _ _ _ _ _ _ _ _ _ e x z => Better.combine e x z

/-- The supports needed at the top exist by finiteness. -/
theorem supports_exist (rad : Radial A v ray link)
    (ha : ray a) (hb : ray b) (hne : a ≠ b) (bad : ¬ link a b) :
    ∃ R S, Support ray v a b R S := by
  classical
  obtain ⟨hd,c,hc,s,t,e⟩ := rad.2 a b ha hb hne bad
  let w (i : X) := det (v i) (v b) / det (v a) (v b)
  let z (i : X) := det (v a) (v i) / det (v a) (v b)
  let F (i : X) := (1-w i)/z i
  let H (i : X) := (1-z i)/w i
  have ne : A.Nonempty := ⟨c, rad.1 c hc⟩
  obtain ⟨i,_,hi⟩ := A.exists_max_image F ne
  obtain ⟨j,_,hj⟩ := A.exists_max_image H ne
  refine ⟨max 1 (F i), max 1 (H j), le_max_left _ _, le_max_left _ _, ?_⟩
  intro d hr p q he
  have fp := (hi d (rad.1 d hr)).trans (le_max_right 1 _)
  have hp := (hj d (rad.1 d hr)).trans (le_max_right 1 _)
  have wp : w d = p := by simp only [w,he.2.2.2,det_left,mul_div_cancel_right₀ _ hd]
  have zq : z d = q := by simp only [z,he.2.2.2,det_right,mul_div_cancel_right₀ _ hd]
  have hF : F d = (1-p)/q := by unfold F; rw [wp,zq]
  have hH : H d = (1-q)/p := by unfold H; rw [wp,zq]
  rw [hF,div_le_iff₀ he.2.1] at fp
  rw [hH,div_le_iff₀ he.1] at hp
  constructor <;> linarith only [fp,hp]

theorem active_comparison (G : CAT Y) (rad : Radial A v ray link)
    (radii : ∀ i, ray i → dist y (g i)^2 ≤ sq (v i))
    (short : ∀ i j, ray i → ray j → i ≠ j → link i j →
      dist (g i) (g j)^2 < distSq (v i) (v j))
    (ha : ray a) (hb : ray b) (hne : a ≠ b)
    (ea : dist y (g a)^2 = sq (v a)) (eb : dist y (g b)^2 = sq (v b)) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ r, 0 < r → r ≤ d →
      dist (G.seg y (g a) r) (G.seg y (g b) r)^2 < r^2 * distSq (v a) (v b) := by
  have ex : ∃ R S, Better G v g y a b R S := by
    by_cases h : link a b
    · refine ⟨1,1,1,zero_lt_one,le_rfl,?_⟩
      simpa [G.stop,budget] using short a b ha hb hne h
    obtain ⟨R,S,sup⟩ := supports_exist rad ha hb hne h
    exact ⟨R,S,better_supported G rad radii short ha hb hne sup⟩
  obtain ⟨R,S,h⟩ := ex
  simpa only [budget,ea,eb,sub_self,mul_zero,add_zero] using h.shrink

end UltrametricPotentials.Intrinsic
