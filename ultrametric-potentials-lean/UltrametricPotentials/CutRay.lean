import CutTriangulation

/-!
# Following a ray through one triangle

The half-line runs from p₀ away from p₁. The moment at a moving
point of this line is affine, with slope H(j) - H(i).
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments
open Set

variable {p : ℕ → Plane} {i j l k r : ℕ} {s t u : ℝ}

def axis (p : ℕ → Plane) (t : ℝ) : Plane := point (p 0) (p 1) (-t)
def torque (p : ℕ → Plane) (i j : ℕ) (t : ℝ) : ℝ := area (p i) (p j) (axis p t)

@[simp] theorem axis_zero (p : ℕ → Plane) : axis p 0 = p 0 := by
  simp [axis,point,Intrinsic.lin]

theorem affine (p : ℕ → Plane) (i j : ℕ) (t : ℝ) :
    torque p i j t = area (p i) (p j) (p 0) + t * (height p j - height p i) := by
  simp only [torque,axis,point,Intrinsic.lin,height,area,Tight.orient]; ring

theorem at_vertex (p : ℕ → Plane) (i : ℕ) (t : ℝ) :
    torque p i 0 t = -(t * height p i) := by
  rw [affine,repeatRight,height_zero]; ring

theorem stays_nonpos (earlier : s < t) (a : 0 ≤ torque p i j s)
    (b : torque p i j t ≤ 0) : ∀ w, t ≤ w → torque p i j w ≤ 0 := by
  intro w le
  rw [affine] at a b ⊢
  have slope : height p j - height p i ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr earlier)
    linarith only [a,b]
  linarith only [b,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr le) slope]

/-- Crossing the oriented edge lr. The right endpoint may lie exactly
on the line. The strict sign on the left makes the denominator positive. -/
structure Hit (p : ℕ → Plane) (l r : ℕ) (t : ℝ) : Prop where
  left : 0 < height p l
  right : height p r ≤ 0
  onEdge : ∃ u ∈ Ioc (0:ℝ) 1, axis p t = point (p l) (p r) u

theorem Hit.line (hit : Hit p l r t) : torque p l r t = 0 := by
  obtain ⟨u,_,e⟩ := hit.onEdge
  rw [torque,e,collinear]

theorem Hit.endpoint (hit : Hit p l r t) (zero : height p r = 0) : axis p t = p r := by
  obtain ⟨u,hu,e⟩ := hit.onEdge
  have h := congrArg (area (p 0) (p 1)) e
  rw [axis,collinear,along] at h
  change 0 = (1-u)*height p l+u*height p r at h
  rw [zero,mul_zero,add_zero] at h
  have he := (mul_eq_zero.mp h.symm).resolve_right hit.left.ne'
  rw [e,show u = 1 from (sub_eq_zero.mp he).symm]
  simp [point,Intrinsic.lin]

theorem Hit.closed (hit : Hit p l r t) :
    ∃ u ∈ Icc (0:ℝ) 1, axis p t = point (p l) (p r) u := by
  obtain ⟨u,hu,e⟩ := hit.onEdge
  exact ⟨u,⟨hu.1.le,hu.2⟩,e⟩

theorem Hit.interior (hit : Hit p l r t) (neg : height p r < 0) :
    ∃ u ∈ Ioo (0:ℝ) 1, axis p t = point (p l) (p r) u := by
  obtain ⟨u,hu,e⟩ := hit.onEdge
  refine ⟨u,⟨hu.1,lt_of_le_of_ne hu.2 ?_⟩,e⟩
  intro eq
  have h := congrArg (area (p 0) (p 1)) e
  rw [axis,collinear,along,eq,sub_self,zero_mul,zero_add,one_mul] at h
  exact neg.ne h.symm

theorem next_hit (hl : 0 < height p l) (hr : height p r ≤ 0)
    (before : 0 < torque p l r t) : ∃ w, t < w ∧ Hit p l r w := by
  let d := height p l - height p r
  have hd : 0 < d := sub_pos.mpr (hr.trans_lt hl)
  let a := area (p l) (p r) (p 0)
  let w := a/d
  let b := height p l / d
  have bw : b*d = height p l := div_mul_cancel₀ _ hd.ne'
  have aw : w*d = a := div_mul_cancel₀ _ hd.ne'
  have hb : b ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos hl hd,(div_le_one hd).mpr ((le_sub_self_iff _).mpr hr)⟩
  have later : t < w := by
    apply lt_of_mul_lt_mul_right _ hd.le
    rw [affine] at before
    rw [aw]; unfold a d
    linarith only [before]
  refine ⟨w,later,hl,hr,b,hb,?_⟩
  have balance : d * (axis p w).1 = d * (point (p l) (p r) b).1 ∧
      d * (axis p w).2 = d * (point (p l) (p r) b).2 := by
    simp only [axis,point,Intrinsic.lin]
    have e1 := congrArg (fun x => x*((p 0).1-(p 1).1)) aw
    have e2 := congrArg (fun x => x*((p 0).2-(p 1).2)) aw
    have f1 := congrArg (fun x => x*((p r).1-(p l).1)) bw
    have f2 := congrArg (fun x => x*((p r).2-(p l).2)) bw
    simp only [d,a,height,area,Tight.orient] at e1 e2 f1 f2 ⊢
    constructor
    · linarith only [e1,f1]
    · linarith only [e2,f2]
  exact Prod.ext (mul_left_cancel₀ hd.ne' balance.1) (mul_left_cancel₀ hd.ne' balance.2)

theorem branch (hit : Hit p l r t) (neg : height p r < 0)
    (face : 0 < area (p l) (p k) (p r)) :
    0 < torque p l k t ∧ 0 < torque p k r t := by
  obtain ⟨u,hu,e⟩ := hit.interior neg
  rw [torque,torque,e,along,along,repeatLeft,repeatRight,rotate (p l) (p k) (p r)]
  rw [mul_zero,mul_zero,zero_add,add_zero]
  exact ⟨mul_pos hu.1 face,mul_pos (sub_pos.mpr hu.2) face⟩

end UltrametricPotentials.Moments
