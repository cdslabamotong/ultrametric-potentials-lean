import NetLaw
/-! Telescoping with auxiliary vertices and coincident assignments. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace UltrametricPotentials.Network
open Finset
open scoped Classical
variable {n m : ℕ} {b : Table n} {i j k : Fin n} {r : ℝ}

variable {X : Type*} {d : X → X → ℝ} {H : ℝ} {P : Group n → X → ℝ}
  {L : ℝ} {U : Finset X}
variable [DecidableEq X]

theorem tree_contact (h : Law d H P) (t : Tree d U L) :
    ∃ z : X, ∀ B : X → Group n,
      ∑ a ∈ U, P (B a) a ≤ P (U.biUnion B) z + K * L := by
  induction t with
  | one x => exact ⟨x,fun B => by simp⟩
  | @grow S l x y _ hx hy ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z,fun B => ?_⟩
    let B' : X → Group n := fun a => if a = x then B x ∪ B y else B a
    have union : S.biUnion B' = (insert y S).biUnion B := by
      ext k
      rw [biUnion_insert,mem_union,mem_biUnion,mem_biUnion]
      constructor
      · rintro ⟨a,ha,m⟩
        by_cases e : a = x
        · subst a
          simp only [B',if_true,mem_union] at m
          exact m.elim (fun p => Or.inr ⟨x,hx,p⟩) Or.inl
        exact Or.inr ⟨a,ha,by simpa [B',e] using m⟩
      · rintro (m|⟨a,ha,m⟩)
        · exact ⟨x,hx,by simp [B',m]⟩
        refine ⟨a,ha,?_⟩
        by_cases e : a = x
        · subst a
          simp [B',m]
        simp [B',e,m]
    have add : (∑ a ∈ S, P (B a) a) + P (B y) x ≤ ∑ a ∈ S, P (B' a) a := by
      have aux : (∑ a ∈ S, if a = x then P (B y) x else 0) = P (B y) x := by simp [hx]
      rw [← aux,← sum_add_distrib]
      apply sum_le_sum
      intro a _
      by_cases e : a = x
      · subst a
        simpa [B'] using h.merge (B x) (B y) x
      simp [B',e]
    have v := add.trans (hz B')
    rw [union] at v
    rw [sum_insert hy,mul_add]
    linarith only [v,h.step (B y) x y]

theorem contact {Y : Type*} (h : Law d H P)
    (sym : ∀ x y, d x y = d y x) (nn : ∀ x y, 0 ≤ d x y)
    (I : Finset Y) (ne : I.Nonempty) (a : Y → X) (B : Y → Group n)
    (all : I.biUnion B = univ) (E : Finset (X × X))
    (sp : Spans (I.image a) E) :
    H + ∑ j ∈ I, P (B j) (a j) ≤ K * length d E := by
  obtain ⟨S,l,inc,t,bound⟩ := sp.prune (ne.image a) sym nn
  obtain ⟨z,hz⟩ := tree_contact h t
  let F (x : X) := I.filter fun j => a j = x
  let C (x : X) := (F x).biUnion B
  have maps : ∀ j ∈ I, a j ∈ S := fun j hj => inc (mem_image_of_mem _ hj)
  have cover : S.biUnion C = univ := by
    apply eq_univ_of_forall
    intro k
    obtain ⟨j,hj,m⟩ := mem_biUnion.mp (all.symm ▸ mem_univ k : k ∈ I.biUnion B)
    exact mem_biUnion.mpr ⟨a j,maps j hj,mem_biUnion.mpr
      ⟨j,mem_filter.mpr ⟨hj,rfl⟩,m⟩⟩
  have localBound : (∑ j ∈ I, P (B j) (a j)) ≤ ∑ x ∈ S, P (C x) x := by
    rw [← sum_fiberwise_of_maps_to maps (fun j => P (B j) (a j))]
    apply sum_le_sum
    intro x _
    apply le_trans _ (h.branch (F x) B x)
    exact le_of_eq (sum_congr rfl (fun j hj => by rw [(mem_filter.mp hj).2]))
  have v := localBound.trans (hz C)
  rw [cover,h.total] at v
  linarith only [v,mul_le_mul_of_nonneg_left bound Kpos.le]

end UltrametricPotentials.Network
