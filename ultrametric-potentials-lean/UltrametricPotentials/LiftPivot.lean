import LiftPlane

/-! Finite pivots of affine minorants. The minimum positive-direction
ratio is attained, including when its value is zero. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Delaunay
open Moments EligibleGraph Finset
open scoped Classical

variable {n : ℕ} {p : Sites n} {h w : Fin n → ℝ} {i j k l : Fin n}
  {f g : Plane → ℝ} {X : Plane} {S T : Set (Fin n)}

def Lower (p : Sites n) (w : Fin n → ℝ) (i j k : Fin n) : Prop :=
  0 < area (p i) (p j) (p k) ∧ Below p w (sheet p w i j k)

theorem pivot (b : Below p w f) (g : Plane → ℝ) (a : ∃ l, 0 < g (p l)) :
    ∃ t : ℝ, ∃ l, 0 < g (p l) ∧ t = (w l - f (p l)) / g (p l) ∧
      Below p w (fun x => f x + t*g x) ∧ f (p l) + t*g (p l) = w l := by
  let U := univ.filter (fun l => 0 < g (p l))
  have mem (l : Fin n) : l ∈ U ↔ 0 < g (p l) := by simp [U]
  obtain ⟨z,hz⟩ := a
  obtain ⟨l,hl,m⟩ := exists_min_image U (fun k => (w k - f (p k)) / g (p k))
    ⟨z,(mem z).mpr hz⟩
  have pos := (mem l).mp hl
  let t := (w l - f (p l)) / g (p l)
  have nn : 0 ≤ t := div_nonneg (sub_nonneg.mpr (b l)) pos.le
  refine ⟨t,l,pos,rfl,?_,?_⟩
  · intro k
    by_cases d : 0 < g (p k)
    · exact add_le_of_le_sub_left ((le_div_iff₀ d).mp (m k ((mem k).mpr d)))
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos nn (le_of_not_gt d))).trans
      (b k)
  unfold t
  rw [div_mul_cancel₀ _ pos.ne',add_sub_cancel]

theorem Spans.through (u : Spans p) (i : Fin n) :
    ∃ j k, 0 < area (p i) (p j) (p k) := by
  have d : ∃ j, p i ≠ p j := by
    by_contra! a
    obtain ⟨x,y,z,e⟩ := u
    exact e (by rw [← a x,← a y,repeatPair])
  obtain ⟨j,ne⟩ := d
  obtain ⟨k,e⟩ := u.off ne
  rcases lt_or_gt_of_ne e with neg|pos
  · exact ⟨k,j,by rw [flipRight]; exact neg_pos.mpr neg⟩
  exact ⟨j,k,pos⟩

theorem Lower.of_contacts (flat : Flat f) (b : Below p w f)
    (d : 0 < area (p i) (p j) (p k)) (a : f (p i) = w i) (c : f (p j) = w j)
    (e : f (p k) = w k) : Lower p w i j k :=
  ⟨d,by rw [flat.interpolate_three d a c e]; exact b⟩

/-- Pivot about a line through two contacts until a third is reached. -/
theorem second_pivot (flat : Flat f) (b : Below p w f)
    (a : f (p i) = w i) (c : f (p j) = w j)
    (pos : ∃ k, 0 < area (p i) (p j) (p k)) :
    ∃ k, Lower p w i j k := by
  obtain ⟨t,k,d,_,v,e⟩ := pivot b _ pos
  exact ⟨k,Lower.of_contacts (flat.tilt (flat_area _ _) t) v d
    (by simp [a]) (by simp [c]) e⟩

/-- Every height vector on a spanning placement has a lower triangle. -/
theorem lower_exists (u : Spans p) (w : Fin n → ℝ) :
    ∃ i j k, Lower p w i j k := by
  have nh : (univ : Finset (Fin n)).Nonempty := by
    obtain ⟨x,_⟩ := u
    exact ⟨x,mem_univ _⟩
  obtain ⟨i,_,m⟩ := exists_min_image univ w nh
  obtain ⟨a,z,az⟩ := u.through i
  have b : Below p w (fun _ => w i) := fun k => m k (mem_univ k)
  obtain ⟨t,j,d,_,below,atj⟩ := pivot b (area (p i) (p a)) ⟨z,az⟩
  have flat := (flat_const (w i)).tilt (flat_area (p i) (p a)) t
  have ati : w i + t * area (p i) (p a) (p i) = w i := by simp
  obtain ⟨k,e⟩ := u.off (i := i) (j := j)
    (fun eq => d.ne' (by rw [← eq,repeatLeft]))
  rcases lt_or_gt_of_ne e with neg|pos
  · exact ⟨j,i,second_pivot flat below atj ati ⟨k,by rw [Moments.flip]; exact neg_pos.mpr neg⟩⟩
  exact ⟨i,j,second_pivot flat below ati atj ⟨k,pos⟩⟩

/-- Select a highest lower triangle over the specified point. -/
theorem best_exists (u : Spans p) (w : Fin n → ℝ) (X : Plane) :
    ∃ i j k, Lower p w i j k ∧
      ∀ a b c, Lower p w a b c → sheet p w a b c X ≤ sheet p w i j k X := by
  let U := (univ : Finset (Fin n × Fin n × Fin n)).filter
    (fun t => Lower p w t.1 t.2.1 t.2.2)
  have mem (a b c : Fin n) : (a,b,c) ∈ U ↔ Lower p w a b c := by simp [U]
  obtain ⟨i,j,k,e⟩ := lower_exists u w
  obtain ⟨⟨a,b,c⟩,m,d⟩ := exists_max_image U
    (fun t => sheet p w t.1 t.2.1 t.2.2 X) ⟨(i,j,k),(mem i j k).mpr e⟩
  exact ⟨a,b,c,(mem a b c).mp m,fun x y z r => d (x,y,z) ((mem x y z).mpr r)⟩

end UltrametricPotentials.Delaunay
