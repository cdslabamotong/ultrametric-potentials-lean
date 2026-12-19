import ChordSweep

/-!
# Producing the finite subdivision data

Sweep towards the nearer endpoint. In the collinear case the corner would
lie between x and the farther endpoint, which is impossible on a free ray.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Intrinsic
open Set

variable {X : Type*} [MetricSpace X] {A C : Finset X} {x a b : X} {v : X → Plane}

theorem same_direction (d : Development v C) (h0 : v x = (0,0))
    (ha : Straight v x a) (hb : Straight v x b) (bad : ¬ Straight v a b)
    (e : det (v a) (v b) = 0) : dot (v a) (v b) = dist x a * dist x b := by
  have h := det_sq (v a) (v b)
  rw [e,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,ha.radius h0,hb.radius h0,← mul_pow] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with p | p
  · exact p
  have lt : distSq (v a) (v b) < dist a b ^ 2 := lt_of_le_of_ne (d.short a b) bad
  rw [dist_formula,ha.radius h0,hb.radius h0,p] at lt
  have tr := (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg)).mpr
    (dist_triangle_left a b x)
  linarith only [lt,tr]

theorem split_ordered (G : CAT X) (d : Development v C) (sub : C ⊆ A)
    (h0 : v x = (0,0)) (hx : x ∉ A) (ha : Ray x A a) (hb : Ray x A b)
    (bad : ¬ Straight v a b) (le : dist x a ≤ dist x b) :
    det (v a) (v b) ≠ 0 ∧ ∃ k, Ray x A k ∧ ∃ s t, Inside v a b k s t := by
  obtain ⟨t,ht,h,c,hc,between⟩ := sweep G d sub h0 hx ha hb bad
  have tu : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  obtain ⟨vp,hp⟩ := radial_segment d G h0 (ha.straight d sub) tu
  have vb := hb.straight d sub
  constructor
  · intro zero
    have co := same_direction d h0 (ha.straight d sub) vb bad zero
    have l : t*dist x a ≤ dist x b :=
      (mul_le_of_le_one_left dist_nonneg ht.2.le).trans le
    have e : dist (G.seg x a t) b = dist x b - t*dist x a := by
      apply (sq_eq_sq₀ dist_nonneg (sub_nonneg.mpr l)).mp
      unfold Straight at h
      rw [← h,dist_formula,hp.radius h0,vb.radius h0,G.left _ _ tu,vp,
        show dot (scale t (v a)) (v b) = t*dot (v a) (v b) by
          simp only [dot,scale]; ring,co]
      ring
    linarith only [between.2.2, hb.2 c (sub hc) between.2.1, e,
      dist_triangle x (G.seg x a t) c, G.left x a tu]
  · obtain ⟨u,hu,eu⟩ := between.param G
    have un : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le,hu.2.le⟩
    have sc := visible_chord d G h0 hp vb h un
    have vc := developed_segment d G h un
    rw [eu] at sc vc
    obtain ⟨k,ray,r,hr,ek⟩ := first_ray G hx (sub hc)
    have vk := (radial_segment d G h0 sc ⟨hr.1.le,hr.2⟩).1
    rw [ek,vc,vp,lin_scale] at vk
    have pu := sub_pos.mpr hu.2
    refine ⟨k,ray,r*(1-u)*t,r*u,mul_pos (mul_pos hr.1 pu) ht.1,mul_pos hr.1 hu.1,?_,?_⟩
    · linarith only [mul_lt_mul_of_pos_left ht.2 (mul_pos hr.1 pu),hr.2]
    · rw [vk]
      apply Prod.ext <;> simp only [lin,scale] <;> ring

theorem radial_source (G : CAT X) (d : Development v C) (sub : C ⊆ A)
    (h0 : v x = (0,0)) (hx : x ∉ A) : Radial A v (Ray x A) (Straight v) := by
  refine ⟨fun i hi => hi.1,?_⟩
  intro i j hi hj _ bad
  rcases le_total (dist x i) (dist x j) with le | le
  · exact split_ordered G d sub h0 hx hi hj bad le
  · obtain ⟨hd,k,hk,s,t,e⟩ := split_ordered G d sub h0 hx hj hi (fun h => bad h.symm) le
    rw [det_swap] at hd
    exact ⟨fun z => hd (by rw [z,neg_zero]),k,hk,t,s,e.flip⟩

omit [MetricSpace X] in
theorem Radial.scale_up {ray : X → Prop} {link : X → X → Prop}
    (h : Radial A v ray link) {k : ℝ} (hk : 0 < k) :
    Radial A (fun a => scale k (v a)) ray link := by
  refine ⟨h.1,?_⟩
  intro i j hi hj ne bad
  obtain ⟨hd,l,hl,s,t,e⟩ := h.2 i j hi hj ne bad
  constructor
  · have eq : det (scale k (v i)) (scale k (v j)) = k^2*det (v i) (v j) := by
      simp only [scale,det]; ring
    exact eq.symm ▸ mul_ne_zero (sq_pos_of_pos hk).ne' hd
  · refine ⟨l,hl,s,t,e.1,e.2.1,e.2.2.1,?_⟩
    dsimp only
    rw [e.2.2.2]
    apply Prod.ext <;> simp only [lin,scale] <;> ring

end UltrametricPotentials.Intrinsic
