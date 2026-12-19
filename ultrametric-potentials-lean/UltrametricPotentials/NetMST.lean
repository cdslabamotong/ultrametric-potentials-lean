import NetTrees
import EligibleConnectivity
/-! Prim growth and a matching lower bound, including ties. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace UltrametricPotentials.Network
open Finset
open scoped Classical
variable {n m : ℕ} {b : Table n} {i j k : Fin n} {r : ℝ}

variable {A T : Group n} {d : Table n} {p : Sites n}

theorem height_one (b : Table n) (x : Fin n) : heightSum b {x} = 0 := by
  simp [heightSum,areaSum,classes]

theorem height_insert (u : PositiveUltra b) (hi : i ∈ A)
    (best : ∀ k ∈ A, b i j ≤ b k j) :
    heightSum b (insert j A) = heightSum b A + b i j := by
  conv => rhs; arg 2; rw [← layer u i j]
  unfold heightSum areaSum
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  have eq : classes b t (insert j A) = insert (ball b t j) (classes b t A) :=
    image_insert _ _ _
  dsimp only
  rw [eq,← mul_add]
  by_cases h : t ≤ b i j
  · have out : ball b t j ∉ classes b t A := by
      intro hh
      obtain ⟨k,hk,e⟩ := mem_image.mp hh
      have q := own u ht j
      rw [← e] at q
      exact (not_lt_of_ge (h.trans (best k hk))) (in_ball.mp q)
    rw [card_insert_of_not_mem out,if_pos h]
    push_cast
    ring
  · have inside : ball b t j ∈ classes b t A :=
      mem_image.mpr ⟨i,hi,same_ball u (lt_of_not_ge h)⟩
    rw [insert_eq_of_mem inside,if_neg h,add_zero]

theorem tree_lower (u : PositiveUltra b) (dom : ∀ i j, b i j ≤ d i j)
    {L : ℝ} (t : Tree d A L) : heightSum b A ≤ L := by
  induction t with
  | one => exact (height_one _ _).le
  | @grow A l x y _ hx _ ih =>
    obtain ⟨i,hi,best⟩ := exists_min_image A (fun k => b k y) ⟨x,hx⟩
    rw [height_insert u hi best]
    exact add_le_add ih ((best x hx).trans (dom x y))

def Greedy (b d : Table n) (T : Group n) :=
  ∀ A : Group n, A.Nonempty → A ⊂ T →
    ∃ i ∈ A, ∃ j ∈ T, j ∉ A ∧ d i j = b i j ∧ ∀ k ∈ A, b i j ≤ b k j

theorem prim (u : PositiveUltra b) (g : Greedy b d T) (ne : T.Nonempty) :
    Tree d T (heightSum b T) := by
  suffices ∀ a : ℕ, ∀ A : Group n, T.card - A.card = a → A ⊆ T →
      Tree d A (heightSum b A) → Tree d T (heightSum b T) by
    obtain ⟨x,hx⟩ := ne
    exact this _ {x} rfl (singleton_subset_iff.mpr hx) (by rw [height_one]; exact .one _)
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro A eq sub h
    by_cases back : T ⊆ A
    · rwa [← Subset.antisymm sub back]
    have ss : A ⊂ T := ⟨sub,back⟩
    obtain ⟨i,hi,j,hj,out,e,m⟩ := g A h.some ss
    have lt := card_lt_card ss
    apply ih (T.card - (insert j A).card) (by rw [card_insert_of_not_mem out]; omega)
      (insert j A) rfl (insert_subset hj sub)
    rw [height_insert u hi m,← e]
    exact .grow i j h hi out

theorem mst_eq (u : PositiveUltra b) (dom : ∀ i j, b i j ≤ d i j)
    (g : Greedy b d T) (ne : T.Nonempty) : mst d T = heightSum b T := by
  have min : IsLeast {l | Tree d T l} (heightSum b T) :=
    ⟨prim u g ne,fun _ h => tree_lower u dom h⟩
  exact min.csInf_eq

theorem ultra_mst (u : PositiveUltra b) (ne : T.Nonempty) : mst b T = heightSum b T := by
  apply mst_eq u (fun _ _ => le_rfl) _ ne
  intro A ha s
  obtain ⟨j,hj,o⟩ := not_subset.mp s.2
  obtain ⟨i,hi,h⟩ := exists_min_image A (fun k => b k j) ha
  exact ⟨i,hi,j,hj,o,rfl,h⟩

def siteDist (p : Sites n) : Table n := fun i j => euclidean (p i) (p j)

theorem direct_le (hb : IsBottleneck p b) (i j : Fin n) : b i j ≤ siteDist p i j := by
  have h := euclidean_spec (p i) (p j)
  exact (sq_le_sq₀ (hb.nonneg i j) h.1).mp ((hb.direct i j).trans_eq h.2.symm)

theorem plane_greedy (hb : IsBottleneck p b) : Greedy b (siteDist p) univ := by
  intro A ha sub
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,_,hy⟩ := not_subset.mp sub.2
  obtain ⟨i,j,h,e⟩ := hb.eligible_cut (P := fun x => x ∈ A) hx hy
  refine ⟨i,h.1,j,mem_univ _,h.2.1,((eligible_iff_length hb).mp e).2,?_⟩
  intro k hk
  obtain ⟨v,w,hv,hw,small⟩ := EligibleGraph.exit_step (P := fun x => x ∈ A)
    (hb.attained k j) hk h.2.1
  exact (sq_le_sq₀ (hb.nonneg i j) (hb.nonneg k j)).mp
    (e.2.symm.le.trans ((h.2.2 v w hv hw).trans small))

theorem plane_mst (hp : Function.Injective p) (hb : IsBottleneck p b) (hn : 0 < n) :
    mst (siteDist p) univ = heightSum b univ :=
  mst_eq (hb.toUltra hp) (direct_le hb) (plane_greedy hb) ⟨⟨0,hn⟩,mem_univ _⟩

end UltrametricPotentials.Network
