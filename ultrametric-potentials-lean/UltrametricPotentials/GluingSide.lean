import MetricPieces

/-!
# Comparing a side in one piece with a vertex in the other

First transport comparison through a point on a second side of the
triangle. Two such transports reduce the claim to the common seam.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Intrinsic
open Set
variable {X : Type*} [MetricSpace X] {U V : Set X} {a b p z : X}

theorem Piece.transfer (h : Piece U) (ha : a ∈ U) (hb : b ∈ U) (hp : p ∈ U)
    (split : dist a z = dist a p + dist p z)
    (bridge : ∀ s ∈ Icc (0:ℝ) 1, ∃ w ∈ U, At p b s w ∧ CN p b z s w) :
    Across U a b z := by
  by_cases ep : p = z
  · exact h.comparison ha hb (ep ▸ hp)
  intro t ht x hx ax
  by_cases ea : a = p
  · subst p
    obtain ⟨w,hw,aw,cn⟩ := bridge t ht
    have d := h.comparison ha hb hx t ht w hw aw
    unfold CN at d
    rw [dist_comm x a,ax.1,ax.2] at d
    have e : x = w := dist_eq_zero.mp (sq_eq_zero_iff.mp (by
      linarith only [d,sq_nonneg (dist x w)]))
    exact e.symm ▸ cn
  rcases ht.2.eq_or_lt with rfl|lt
  · rw [ax.one]; simp [CN]
  have pos := mul_pos (sub_pos.mpr lt) (dist_pos.mpr ea)
  have pe := dist_pos.mpr ep
  let q := dist p z / (dist p z + (1-t)*dist a p)
  have den := add_pos pe pos
  have hq : 0 < q := div_pos pe den
  have lq : q < 1 := (div_lt_one den).mpr (lt_add_of_pos_right _ pos)
  have id : q*(dist p z + (1-t)*dist a p) = dist p z := div_mul_cancel₀ _ den.ne'
  have bal : q*(1-t)*dist a p - (1-q)*dist p z = 0 := by linarith only [id]
  have hs : q*t ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg hq.le ht.1,
    (mul_le_of_le_one_right hq.le ht.2).trans lq.le⟩
  obtain ⟨w,hw,aw,zw⟩ := bridge (q*t) hs
  have xw := h.comparison hp hb hx _ hs w hw aw
  have xp := h.comparison ha hb hp _ ht x hx ax
  unfold CN at xw xp zw
  rw [ax.2] at xw
  rw [dist_comm p x,dist_comm p a] at xp
  rw [dist_comm z p] at zw
  have mq := sub_pos.mpr lq
  have via := via_point x z w hq mq
  rw [add_sub_cancel,one_mul] at via
  unfold CN
  rw [dist_comm z x,dist_comm z a,split]
  apply le_of_mul_le_mul_left _ (mul_pos hq mq)
  linarith only [via, mul_le_mul_of_nonneg_left xw hq.le,
    mul_le_mul_of_nonneg_left xp (mul_nonneg hq.le (sub_nonneg.mpr hs.2)),
    mul_le_mul_of_nonneg_left zw mq.le, congrArg (fun u : ℝ => u^2) bal]

theorem Seam.across (seam : Seam U V) (u : Piece U) (v : Piece V)
    (ha : a ∈ U) (hb : b ∈ U) (hz : z ∈ U ∪ V) : Across U a b z := by
  rcases hz with hu|hv
  · exact u.comparison ha hb hu
  obtain ⟨p,hp,ap⟩ := seam.cross a ha z hv
  obtain ⟨q,hq,bq⟩ := seam.cross b hb z hv
  have bp : Across U b p z := by
    apply u.transfer hb hp.1 hq.1 bq
    intro t ht
    obtain ⟨w,hw,aw⟩ := seam.convex q hq p hp t ht
    exact ⟨w,hw.1,aw,v.comparison hq.2 hp.2 hv _ ht w hw.2 aw⟩
  apply u.transfer ha hb hp.1 ap
  intro t ht
  obtain ⟨w,hw,aw,_⟩ := u p hp.1 b hb t ht
  exact ⟨w,hw,aw,bp.symm _ ht w hw aw⟩

end UltrametricPotentials.Intrinsic
