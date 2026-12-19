import GluingSide
import DescentMoves

/-!
# Gluing CAT(0) pieces

Interpolate toward an arbitrary third vertex from the crossing point.
Comparison on each side forces comparison at the crossing point. Finally
interpolate along either half to obtain comparison on the entire side.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Intrinsic
open Set
variable {X : Type*} [MetricSpace X] {U V : Set X} {a b p z : X} {r t : ℝ}

theorem Seam.at_crossing (seam : Seam U V) (u : Piece U) (v : Piece V)
    (ha : a ∈ U) (hb : b ∈ V) (hp : p ∈ U ∩ V)
    (hr : r ∈ Ioo (0:ℝ) 1) (e : At a b r p) (hz : z ∈ U ∪ V) :
    CN a b z r p := by
  unfold CN
  by_contra bad
  obtain ⟨t,ht,neg⟩ := small_pos (tiny_affine (sub_neg.mpr (lt_of_not_ge bad))
    (dist z p^2)) zero_lt_one
  have ti : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have ha' : a ∈ U ∪ V := Or.inl ha
  have hb' : b ∈ U ∪ V := Or.inr hb
  have ex : ∃ w, CN p z a t w ∧ CN p z b t w := by
    rcases hz with hz|hz
    · obtain ⟨w,hw,aw,_⟩ := u p hp.1 z hz _ ti
      exact ⟨w,seam.across u v hp.1 hz ha' _ ti w hw aw,
        seam.across u v hp.1 hz hb' _ ti w hw aw⟩
    · rw [union_comm] at ha' hb'
      obtain ⟨w,hw,aw,_⟩ := v p hp.2 z hz _ ti
      exact ⟨w,seam.symm.across v u hp.2 hz ha' _ ti w hw aw,
        seam.symm.across v u hp.2 hz hb' _ ti w hw aw⟩
  obtain ⟨w,ca,cb⟩ := ex
  unfold CN at ca cb
  rw [e.1,dist_comm a z,dist_comm p z] at ca
  rw [dist_comm b p,e.2,dist_comm b z,dist_comm p z] at cb
  have pos := sub_pos.mpr hr.2
  have via := via_point a b w pos hr.1
  linarith only [mul_neg_of_pos_of_neg ht.1 neg, via,
    mul_le_mul_of_nonneg_left ca pos.le, mul_le_mul_of_nonneg_left cb hr.1.le]

theorem Seam.partial (seam : Seam U V) (u : Piece U) (v : Piece V)
    (ha : a ∈ U) (hb : b ∈ V) (hp : p ∈ U ∩ V)
    (hr : r ∈ Ioo (0:ℝ) 1) (e : At a b r p)
    (ht : 0 ≤ t) (le : t ≤ r) :
    ∃ x ∈ U ∪ V, At a b t x ∧ ∀ z ∈ U ∪ V, CN a b z t x := by
  let s := t/r
  have hs : s ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg ht hr.1.le,(div_le_one hr.1).mpr le⟩
  have id : s*r = t := div_mul_cancel₀ _ hr.1.ne'
  obtain ⟨x,hx,ax,_⟩ := u a ha p hp.1 _ hs
  rw [← id]
  have left := ax.1
  rw [e.1,← mul_assoc] at left
  refine ⟨x,Or.inl hx,⟨left,?_⟩,?_⟩
  · have right := ax.2
    rw [e.1] at right
    linarith only [left,right,dist_triangle a x b,dist_triangle x p b,e.2]
  · intro z hz
    have cx := seam.across u v ha hp.1 hz _ hs x hx ax
    have cp := seam.at_crossing u v ha hb hp hr e hz
    unfold CN at *
    rw [e.1] at cx
    linarith only [cx,mul_le_mul_of_nonneg_left cp hs.1]

theorem Seam.both (seam : Seam U V) (u : Piece U) (v : Piece V)
    (ha : a ∈ U) (hb : b ∈ U) (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ x ∈ U ∪ V, At a b t x ∧ ∀ z ∈ U ∪ V, CN a b z t x := by
  obtain ⟨x,hx,e,_⟩ := u a ha b hb t ht
  exact ⟨x,Or.inl hx,e,fun _ hz => seam.across u v ha hb hz _ ht x hx e⟩

theorem Seam.mixed (seam : Seam U V) (u : Piece U) (v : Piece V)
    (ha : a ∈ U) (hb : b ∈ V) (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ x ∈ U ∪ V, At a b t x ∧ ∀ z ∈ U ∪ V, CN a b z t x := by
  obtain ⟨p,hp,split⟩ := seam.cross a ha b hb
  by_cases e : p = a
  · subst p
    rw [union_comm]
    exact seam.symm.both v u hp.2 hb ht
  by_cases f : p = b
  · subst p
    exact seam.both u v ha hp.1 ht
  have ap := dist_pos.mpr (Ne.symm e)
  have pb := dist_pos.mpr f
  have ab : 0 < dist a b := by rw [split]; exact add_pos ap pb
  let r := dist a p / dist a b
  have hr : r ∈ Ioo (0:ℝ) 1 := ⟨div_pos ap ab,(div_lt_one ab).mpr
    (by linarith only [pb,split])⟩
  have id : r * dist a b = dist a p := div_mul_cancel₀ _ ab.ne'
  have atp : At a b r p := ⟨id.symm,by linarith only [id,split]⟩
  rcases le_total t r with l|l
  · exact seam.partial u v ha hb hp hr atp ht.1 l
  have rev : 1-r ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hr.2,sub_lt_self _ hr.1⟩
  obtain ⟨x,hx,ax,cx⟩ := seam.symm.partial v u hb ha ⟨hp.2,hp.1⟩ rev atp.swap
    (rev_unit ht).1 (sub_le_sub_left l 1)
  rw [union_comm] at hx cx
  exact ⟨x,hx,by simpa using ax.swap,fun _ hz => (cx _ hz).reverse⟩

theorem Piece.glue (u : Piece U) (v : Piece V) (seam : Seam U V) : Piece (U ∪ V) := by
  intro a ha b hb t ht
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact seam.both u v ha hb ht
  · exact seam.mixed u v ha hb ht
  · rw [union_comm]; exact seam.symm.mixed v u ha hb ht
  · rw [union_comm]; exact seam.symm.both v u ha hb ht

end UltrametricPotentials.Intrinsic
