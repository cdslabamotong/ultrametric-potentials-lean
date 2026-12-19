import IntrinsicCAT
/-!
# The metric source hypotheses of Draft 2, Section 3

Local charts are allowed to overlap. Distinct points of X need not have
distinct developments. A bend means that a marked corner lies strictly
between two points in the intrinsic metric.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Intrinsic
open Set

variable {X : Type*} [MetricSpace X] {A C : Finset X} {x a b c : X} {v : X → Plane}

def Straight (v : X → Plane) (a b : X) := distSq (v a) (v b) = dist a b ^ 2
def Between (a c b : X) := c ≠ a ∧ c ≠ b ∧ dist a b = dist a c + dist c b

structure Development (v : X → Plane) (C : Finset X) : Prop where
  short : ∀ a b, distSq (v a) (v b) ≤ dist a b ^ 2
  bend : ∀ a b, ¬ Straight v a b → ∃ c ∈ C, Between a c b

def Ray (x : X) (A : Finset X) (a : X) : Prop :=
  a ∈ A ∧ ∀ c ∈ A, c ≠ a → dist x a < dist x c + dist c a

theorem Straight.symm (h : Straight v a b) : Straight v b a := by
  rw [Straight,distSq_comm,dist_comm]; exact h

theorem Development.shift (d : Development v C) (x : X) :
    Development (fun i => rel (v x) (v i)) C := by
  constructor
  · intro i j
    rw [dist_shift]; exact d.short _ _
  · intro i j h
    exact d.bend i j (fun e => h ((dist_shift _ _ _).trans e))

theorem Ray.straight (ha : Ray x A a) (d : Development v C) (sub : C ⊆ A) :
    Straight v x a := by
  by_contra h
  obtain ⟨c,hc,_,hne,e⟩ := d.bend _ _ h
  exact (ha.2 _ (sub hc) hne).ne e

theorem Straight.radius (h : Straight v x a) (h0 : v x = (0,0)) :
    sq (v a) = dist x a ^ 2 := by
  rw [← show distSq (v x) (v a) = _ from h,h0]
  simp only [distSq,sq,dot]
  ring

theorem Between.param (h : Between a c b) (G : CAT X) :
    ∃ t ∈ Ioo (0:ℝ) 1, G.seg a b t = c := by
  have p := dist_pos.mpr h.1.symm
  have q := dist_pos.mpr h.2.1
  have l : 0 < dist a b := by linarith [h.2.2]
  let t := dist a c / dist a b
  have ht : t ∈ Ioo (0:ℝ) 1 := ⟨div_pos p l,(div_lt_iff₀ l).mpr (by linarith [h.2.2])⟩
  have e : t*dist a b = dist a c := div_mul_cancel₀ _ l.ne'
  exact ⟨t,ht,G.on_segment ⟨ht.1.le,ht.2.le⟩ e.symm (by linarith [h.2.2])⟩

theorem developed_segment (d : Development v C) (G : CAT X) (h : Straight v a b)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    v (G.seg a b t) = lin (1-t) t (v a) (v b) := by
  apply zero_dist
  rw [chord_identity, show distSq (v a) (v b) = _ from h]
  have l := d.short (G.seg a b t) a
  have r := d.short (G.seg a b t) b
  rw [dist_comm, G.left a b ht] at l
  rw [G.right a b ht] at r
  linarith only [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left r ht.1]

theorem radial_segment (d : Development v C) (G : CAT X) (h0 : v x = (0,0))
    (h : Straight v x a) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    v (G.seg x a t) = scale t (v a) ∧ Straight v x (G.seg x a t) := by
  have e : v (G.seg x a t) = scale t (v a) := by
    rw [developed_segment d G h ht,h0]
    simp [lin,scale]
  refine ⟨e,?_⟩
  rw [Straight,e,G.left _ _ ht,h0]
  have hh := h.radius h0
  rw [mul_pow,← hh]
  simp only [distSq,scale,sq,dot]
  ring

/-- The CAT(0) comparison forces equality all along a straight chord whose
endpoints have the prescribed radial lengths. -/
theorem visible_chord (d : Development v C) (G : CAT X) (h0 : v x = (0,0))
    (ha : Straight v x a) (hb : Straight v x b) (h : Straight v a b)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : Straight v x (G.seg a b t) := by
  apply le_antisymm (d.short _ _)
  refine (G.cn a b x t ht).trans ?_
  rw [← ha.radius h0, ← hb.radius h0, ← show distSq (v a) (v b) = _ from h,
    ← dist_convex, developed_segment d G h ht,h0]
  simp only [sq,dot,distSq]
  exact le_of_eq (by ring)

/-- Take the first prescribed point on a visible radial segment. -/
theorem first_ray (G : CAT X) (hx : x ∉ A) (hc : c ∈ A) :
    ∃ k, Ray x A k ∧ ∃ r ∈ Ioc (0:ℝ) 1, G.seg x c r = k := by
  classical
  let F := A.filter (fun k => dist x c = dist x k + dist k c)
  have cf : c ∈ F := Finset.mem_filter.mpr ⟨hc,by simp⟩
  obtain ⟨k,hk,hm⟩ := F.exists_min_image (dist x) ⟨_,cf⟩
  obtain ⟨ka,e⟩ := Finset.mem_filter.mp hk
  have ne : k ≠ x := fun h => hx (h ▸ ka)
  refine ⟨k,⟨ka,?_⟩,?_⟩
  · intro j hj hne
    by_contra! bad
    have jf : j ∈ F := Finset.mem_filter.mpr ⟨hj,by
      linarith only [dist_triangle x j c,dist_triangle j k c,e,bad]⟩
    exact (not_lt.mpr (hm j jf)) (by linarith [dist_pos.mpr hne])
  · by_cases h : k = c
    · exact ⟨1,⟨zero_lt_one,le_rfl⟩,(G.stop x c).trans h.symm⟩
    obtain ⟨r,hr,her⟩ := Between.param (a:=x) (c:=k) (b:=c) ⟨ne,h,e⟩ G
    exact ⟨r,⟨hr.1,hr.2.le⟩,her⟩

end UltrametricPotentials.Intrinsic
