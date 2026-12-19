import BinaryInterval
/-! A scalar short map is forced to be affine on every tight boundary side. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j k l m r a b : ℕ} {M : Model n} {H : Pattern n} {p : Config}
  {A B C : Arm (Fin (n+1))} {L R : Faces} {I J : Finset ℕ}
namespace TwoLabel
variable {lab : Fin (n+1) → Fin 2}

theorem side_data (M : Model n) (s : RimSide n i j) :
    i ≤ n ∧ j ≤ n ∧ i ≠ j ∧ ∃ I ∈ M.pattern.faces, i ∈ I ∧ j ∈ I := by
  rcases s with ⟨rfl,h⟩ | ⟨rfl,rfl⟩
  · exact ⟨by omega,h,by omega,M.pattern.boundary.successive _ h⟩
  obtain ⟨I,m,a,b⟩ := M.pattern.split.base M.pattern.size
  exact ⟨le_rfl,Nat.zero_le _,M.pattern.boundary.size.ne',I,m,b,a⟩

theorem side_lengths (M : Model n) (s : RimSide n i j) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (M.mark i) (M.put (edgePoint i j t)) = t * cornerDist M.pattern.faces n M.p i j ∧
    dist (M.put (edgePoint i j t)) (M.mark j) = (1-t) * cornerDist M.pattern.faces n M.p i j := by
  obtain ⟨hi,hj,ne,I,m,a,b⟩ := side_data M s
  have e := enlarge (edge_point ne ht) (pair_subset a b)
  have x := segment_length (M.p i) (M.p j) ht.1
  have y := segment_length (M.p i) (M.p j) ht.2
  rw [corner_start,sub_zero] at x
  rw [corner_end] at y
  rw [rim_distance _ _ s,Model.mark,Model.mark,M.put_dist m (corner_mem.mpr a) e,
    M.put_dist m e (corner_mem.mpr b),position_corner _ hi,position_corner _ hj,on_edge hi hj]
  exact ⟨x,y⟩

theorem forced {x y z t : ℝ} (l : |x-z| ≤ t*|x-y|) (r : |z-y| ≤ (1-t)*|x-y|) :
    z = (1-t)*x + t*y := by
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at l r
    linarith only [(neg_le_abs _).trans l,(neg_le_abs _).trans r]
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at l r
  linarith only [(le_abs_self _).trans l,(le_abs_self _).trans r]

theorem tight_affine {r : M.Space → ℝ} (lip : ∀ x y, |r x - r y| ≤ dist x y)
    (mark : ∀ k ≤ n, r (M.mark k) = bit (lab (index n k)))
    (s : RimSide n i j)
    (e : cornerDist M.pattern.faces n M.p i j = costs unitLabels lab (index n i) (index n j))
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    r (M.put (edgePoint i j t)) = (1-t)*bit (lab (index n i)) + t*bit (lab (index n j)) := by
  obtain ⟨hi,hj,_⟩ := side_data M s
  obtain ⟨l,b⟩ := side_lengths M s ht
  unfold costs at e
  rw [e,← span] at l b
  apply forced
  · rw [← mark _ hi,← mark _ hj] at l ⊢
    exact (lip _ _).trans_eq l
  rw [← mark _ hi,← mark _ hj] at b ⊢
  exact (lip _ _).trans_eq b

end TwoLabel

end UltrametricPotentials.Moments.Flip
