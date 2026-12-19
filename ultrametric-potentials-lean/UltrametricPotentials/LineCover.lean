import LineGaps

/-! The closed consecutive gaps cover the whole convex hull. The
extreme sites can be taken to be a pair at maximum distance. -/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Collinear
open Delaunay EligibleGraph Hull Finset
open Moments.Flip
open scoped Classical

variable {n : ℕ} {p : Sites n} {b : Table n} {φ : Coordinates n}
  {i j k l : Fin n} {x y z : Plane} {s t r : ℝ}

theorem extremes (hn : 2 ≤ n) (hp : Function.Injective p) (h : ¬ Spans p) :
    ∃ i j, i ≠ j ∧ region p = segment ℝ (p i) (p j) := by
  obtain ⟨u,_,v,_,d⟩ := one_lt_card.mp
    (show 1 < (univ : Finset (Fin n)).card by rw [card_fin]; exact hn)
  let W : Finset (Fin n × Fin n) := univ
  let cost := fun a : Fin n × Fin n => Moments.Perturb.length (p a.1) (p a.2)
  obtain ⟨⟨i,j⟩,_,g⟩ := exists_max_image W cost ⟨(u,v),mem_univ _⟩
  have max (s t : Fin n) : Moments.Perturb.length (p s) (p t) ≤
      Moments.Perturb.length (p i) (p j) := g (s,t) (mem_univ _)
  have ne : i ≠ j := by
    intro eq
    have pos := (Moments.Reduce.len_pos (hp.ne d)).trans_le (max u v)
    rw [eq] at pos
    simp [Moments.Perturb.length,distSq] at pos
  refine ⟨i,j,ne,Set.Subset.antisymm ?_ (between (site_mem p i) (site_mem p j))⟩
  apply convexHull_min _ (convex_segment _ _)
  rintro _ ⟨k,rfl⟩
  rw [← disk_segment]
  exact Moments.Reduce.diameter (hp.ne ne) (flat h i j k) (max j k) (max k i)

theorem bracket (st : s < t) (a : s ≤ r) (d : r ≤ t) (x y : Plane) :
    interpolate x y r ∈ segment ℝ (interpolate x y s) (interpolate x y t) := by
  have pos := sub_pos.mpr st
  apply mem_segment_iff.mpr
  refine ⟨(r-s)/(t-s),⟨div_nonneg (sub_nonneg.mpr a) pos.le,
    (div_le_one pos).mpr (sub_le_sub_right d _)⟩,?_⟩
  ext <;> simp only [interpolate] <;> field_simp <;> ring

/-- Find an eligible edge covering the parameter r. At the final
endpoint use a strict cut so that both sides remain nonempty. -/
theorem crosses (hb : IsBottleneck p b) (f : Fin n → ℝ) (a : f i = 0) (d : f j = 1)
    (hr : r ∈ Set.Icc (0:ℝ) 1) :
    ∃ u v, Eligible p b u v ∧ f u < f v ∧ f u ≤ r ∧ r ≤ f v := by
  rcases hr.2.eq_or_lt with eq|lt
  · obtain ⟨u,v,⟨l,g,_⟩,e⟩ := hb.eligible_cut (P:=fun k => f k < r)
      (i:=i) (j:=j) (by simp [a,eq]) (by simp [d,eq])
    exact ⟨u,v,e,l.trans_le (not_lt.mp g),l.le,not_lt.mp g⟩
  obtain ⟨u,v,⟨l,g,_⟩,e⟩ := hb.eligible_cut (P:=fun k => f k ≤ r)
    (i:=i) (j:=j) (by simpa [a] using hr.1) (by simpa [d] using lt)
  exact ⟨u,v,e,l.trans_lt (not_le.mp g),l,(not_le.mp g).le⟩

theorem eligible_cover (hn : 2 ≤ n) (hp : Function.Injective p)
    (h : ¬ Spans p) (hb : IsBottleneck p b) (m : x ∈ region p) :
    ∃ i j, Eligible p b i j ∧ x ∈ segment ℝ (p i) (p j) := by
  obtain ⟨i,j,ne,eq⟩ := extremes hn hp h
  rw [eq] at m
  obtain ⟨r,hr,rfl⟩ := mem_segment_iff.mp m
  obtain ⟨f,a,d,w⟩ := axis hp h ne
  obtain ⟨u,v,e,z,l,g⟩ := crosses hb f a d hr
  refine ⟨u,v,e,?_⟩
  rw [w u,w v]
  exact bracket z l g _ _

theorem gap_cover (hn : 2 ≤ n) (hp : Function.Injective p) (h : ¬ Spans p)
    (hb : IsBottleneck p b) :
    x ∈ region p ↔ ∃ i j, Gap p i j ∧ x ∈ segment ℝ (p i) (p j) := by
  constructor
  · intro m
    obtain ⟨i,j,e,d⟩ := eligible_cover hn hp h hb m
    exact ⟨i,j,(eligible_iff_gap hp h hb).mp e,d⟩
  rintro ⟨i,j,_,m⟩
  exact between (site_mem p i) (site_mem p j) m

end UltrametricPotentials.Collinear
