import IntrinsicPlane
import Mathlib.Data.Finset.Prod

/-!
# A finite radial induction replacing the polygonal fan

For a nonstraight pair of rays, insert a visible prescribed point strictly
inside the radial triangle. The two smaller triangles have smaller area.
Choose the inserted point with least sum of its two coefficients. Two
supporting linear inequalities pass to the children and keep track of
the radius deficits. The proof uses no global injectivity of development.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Intrinsic
open Finset

variable {I : Type*} {A : Finset I} {v : I → Plane} {ray : I → Prop}
  {link : I → I → Prop} {a b c : I} {s t R S : ℝ}

def Inside (v : I → Plane) (a b c : I) (s t : ℝ) : Prop :=
  0 < s ∧ 0 < t ∧ s+t < 1 ∧ v c = lin s t (v a) (v b)

def Radial (A : Finset I) (v : I → Plane) (ray : I → Prop) (link : I → I → Prop) : Prop :=
  (∀ i, ray i → i ∈ A) ∧ ∀ a b, ray a → ray b → a ≠ b → ¬link a b →
    det (v a) (v b) ≠ 0 ∧ ∃ c, ray c ∧ ∃ s t, Inside v a b c s t

def Support (ray : I → Prop) (v : I → Plane) (a b : I) (R S : ℝ) : Prop :=
  1 ≤ R ∧ 1 ≤ S ∧ ∀ c, ray c → ∀ s t, Inside v a b c s t →
    1 ≤ s + t*R ∧ 1 ≤ s*S + t

theorem Inside.flip (h : Inside v a b c s t) : Inside v b a c t s :=
  ⟨h.2.1,h.1,by linarith [h.2.2.1],h.2.2.2.trans (lin_swap _ _ _ _)⟩

theorem Support.flip (h : Support ray v a b R S) : Support ray v b a S R := by
  refine ⟨h.2.1,h.1,?_⟩
  intro c hc s t he
  obtain ⟨p,q⟩ := h.2.2 c hc _ _ he.flip
  constructor <;> linarith

def First (ray : I → Prop) (v : I → Plane) (a b : I) (s t : ℝ) : Prop :=
  ∀ d, ray d → ∀ p q, Inside v a b d p q → s+t ≤ p+q

theorem First.flip (h : First ray v a b s t) : First ray v b a t s := by
  intro d hd p q e
  linarith only [h d hd _ _ e.flip]

theorem first_exists (rad : Radial A v ray link)
    (ha : ray a) (hb : ray b) (hne : a ≠ b) (bad : ¬ link a b) :
    det (v a) (v b) ≠ 0 ∧
    ∃ c, ray c ∧ ∃ s t, Inside v a b c s t ∧ First ray v a b s t := by
  classical
  obtain ⟨hd,c,hc,s,t,e⟩ := rad.2 a b ha hb hne bad
  let F := A.filter fun d => ray d ∧ ∃ p q, Inside v a b d p q
  let w (d : I) := (det (v d) (v b) + det (v a) (v d)) / det (v a) (v b)
  have val {d : I} {p q : ℝ} (h : Inside v a b d p q) : w d = p+q := by
    unfold w
    rw [h.2.2.2, det_left, det_right, ← add_mul, mul_div_cancel_right₀ _ hd]
  obtain ⟨d,hmem,hm⟩ := F.exists_min_image w
    ⟨c,mem_filter.mpr ⟨rad.1 c hc,hc,s,t,e⟩⟩
  obtain ⟨_,hr,p,q,he⟩ := mem_filter.mp hmem
  refine ⟨hd,d,hr,p,q,he,?_⟩
  intro k hk r u hu
  rw [← val he, ← val hu]
  exact hm k (mem_filter.mpr ⟨rad.1 _ hk,hk,r,u,hu⟩)

theorem Support.child (h : Support ray v a b R S) (hc : ray c)
    (e : Inside v a b c s t) (m : First ray v a b s t) :
    Support ray v a c (s+t*R) (1/(s+t)) := by
  have hpos := add_pos e.1 e.2.1
  refine ⟨(h.2.2 c hc s t e).1, (le_div_iff₀ hpos).mpr (by linarith [e.2.2.1]), ?_⟩
  intro d hd p q f
  have he : Inside v a b d (p+q*s) (q*t) := by
    refine ⟨add_pos f.1 (mul_pos f.2.1 e.1), mul_pos f.2.1 e.2.1, ?_, ?_⟩
    · linarith only [mul_lt_mul_of_pos_left e.2.2.1 f.2.1,f.2.2.1]
    · rw [f.2.2.2,e.2.2.2,lin_comp]
  constructor
  · linarith only [(h.2.2 d hd _ _ he).1]
  · rw [← mul_div_assoc, mul_one, ← sub_le_iff_le_add, le_div_iff₀ hpos]
    linarith only [m d hd _ _ he]

theorem area_child (e : Inside v a b c s t) (hd : det (v a) (v b) ≠ 0) :
    a ≠ c ∧ |det (v a) (v c)| < |det (v a) (v b)| := by
  have h : det (v a) (v c) = t * det (v a) (v b) := by rw [e.2.2.2,det_right]
  constructor
  · intro eq
    have nz := mul_ne_zero e.2.1.ne' hd
    rw [← h, ← eq] at nz
    exact nz (by unfold det; ring)
  · rw [h,abs_mul,abs_of_pos e.2.1]
    exact mul_lt_of_lt_one_left (abs_pos.mpr hd) (by linarith [e.1,e.2.2.1])

/-- Induction on the smallest-area failing pair. Bounds R,S are arbitrary
support coefficients. The middle coefficient 1/(s+t) cancels on recombination. -/
theorem radial_induction (rad : Radial A v ray link) (P : I → I → ℝ → ℝ → Prop)
    (base : ∀ a b R S, ray a → ray b → a ≠ b → link a b → 1 ≤ R → 1 ≤ S → P a b R S)
    (join : ∀ a b c R S s t, ray a → ray b → ray c → Inside v a b c s t →
      P a c (s+t*R) (1/(s+t)) → P c b (1/(s+t)) (s*S+t) → P a b R S)
    (ha : ray a) (hb : ray b) (hne : a ≠ b) (h : Support ray v a b R S) : P a b R S := by
  classical
  let fail (i j : I) := ray i ∧ ray j ∧ i ≠ j ∧
    ∃ r u, Support ray v i j r u ∧ ¬ P i j r u
  let F := (A ×ˢ A).filter (fun p => fail p.1 p.2)
  have mem {i j : I} (f : fail i j) : (i,j) ∈ F :=
    mem_filter.mpr ⟨mem_product.mpr ⟨rad.1 i f.1,rad.1 j f.2.1⟩,f⟩
  by_contra no
  obtain ⟨⟨i,j⟩,hf,hm⟩ := F.exists_min_image (fun p => |det (v p.1) (v p.2)|)
    ⟨(a,b),mem ⟨ha,hb,hne,R,S,h,no⟩⟩
  have f : fail i j := (mem_filter.mp hf).2
  obtain ⟨hi,hj,ne,r,u,sup,contra⟩ := f
  have bad : ¬link i j := fun e => contra (base i j r u hi hj ne e sup.1 sup.2.1)
  obtain ⟨hd,k,hk,p,q,e,m⟩ := first_exists rad hi hj ne bad
  apply contra
  apply join i j k r u p q hi hj hk e
  · obtain ⟨nik,lt⟩ := area_child e hd
    by_contra hbad
    exact (not_le.mpr lt) (hm (i,k) (mem ⟨hi,hk,nik,_,_,sup.child hk e m,hbad⟩))
  · have hrev : det (v j) (v i) ≠ 0 := by rw [det_swap]; exact neg_ne_zero.mpr hd
    obtain ⟨njk,lt⟩ := area_child e.flip hrev
    have hh := (sup.flip.child hk e.flip m.flip).flip
    rw [add_comm q p, add_comm q (p*u)] at hh
    rw [det_swap (v k) (v j),det_swap (v i) (v j),abs_neg,abs_neg] at lt
    by_contra hbad
    exact (not_le.mpr lt) (hm (k,j) (mem ⟨hk,hj,njk.symm,_,_,hh,hbad⟩))

end UltrametricPotentials.Intrinsic
