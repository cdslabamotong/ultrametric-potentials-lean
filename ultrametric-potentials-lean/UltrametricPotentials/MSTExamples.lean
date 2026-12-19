import MSTUnion
import NetSharp

/-! Loops are excluded by the size constraint. Three different minimum
trees show that eligibility uses an existential quantifier over trees. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Network
open Finset
variable {n : ℕ} {p : Sites n} {b : Table n} {i j : Fin n} {F : Finset (Fin n × Fin n)}

theorem spans_size (hn : 0 < n) (sp : Spans univ F) : n ≤ F.card + 1 := by
  let d : Table n := fun _ _ => 1
  have count {S : Group n} {l : ℝ} (t : Tree d S l) : l + 1 = (S.card : ℝ) := by
    induction t with
    | one => simp
    | @grow A l x y _ _ out ih =>
      rw [card_insert_of_not_mem out]
      push_cast
      rw [← ih]
  obtain ⟨S,l,sub,t,h⟩ := sp.prune (d:=d) ⟨⟨0,hn⟩,mem_univ _⟩
    (fun _ _ => rfl) (fun _ _ => zero_le_one)
  have eq : S = univ := eq_univ_of_forall fun k => sub (mem_univ _)
  subst S
  have c := count t
  simp only [card_univ,Fintype.card_fin] at c
  have l' : l ≤ (F.card : ℝ) := by simpa [length,d] using h
  have nn : (n : ℝ) ≤ (F.card : ℝ) + 1 := by linarith
  exact_mod_cast nn

theorem IsMST.no_loop (t : IsMST p F) (i : Fin n) : (i,i) ∉ F := by
  intro h
  have sp : Spans univ (F.erase (i,i)) := by
    intro A p q
    obtain ⟨e,m,cross⟩ := t.1 A p q
    refine ⟨e,mem_erase.mpr ⟨?_,m⟩,cross⟩
    rintro rfl
    rcases cross with h|h <;> exact h.2 h.1
  have s := spans_size (Nat.zero_le i.val |>.trans_lt i.isLt) sp
  have c := card_lt_card (erase_ssubset h)
  have size := t.2.1
  omega

theorem every_mst_edge (hp : Function.Injective p) (hb : IsBottleneck p b)
    (t : IsMST p F) (e : HasEdge F i j) : Eligible p b i j := by
  refine mst_edge_eligible hp hb t ?_ e
  intro h
  subst j
  exact t.no_loop i (e.elim id id)

theorem eligible_iff_some_mst (hp : Function.Injective p) (hb : IsBottleneck p b) :
    Eligible p b i j ↔ ∃ F, IsMST p F ∧ HasEdge F i j :=
  ⟨eligible_in_mst hp hb,fun ⟨_,t,e⟩ => every_mst_edge hp hb t e⟩

theorem triangle_msts :
    IsMST triangle {(0,1),(0,2)} ∧ IsMST triangle {(1,0),(1,2)} ∧
    IsMST triangle {(2,0),(2,1)} := by
  have h (i j k : Fin 3) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k)
      (all : insert k (insert j ({i} : Group 3)) = univ) :
      IsMST triangle {(i,j),(i,k)} := by
    have s := Record.grow (d:=siteDist triangle) i j (.one i) (mem_singleton_self _)
      (by simpa using a.symm)
    have t := Record.grow i k s (mem_insert_of_mem (mem_singleton_self i))
      (by simp [Ne.symm b,Ne.symm c])
    rw [all,side_one _ _ a,side_one _ _ b] at t
    obtain ⟨sp,cost,_,size⟩ := t.realize
    have z : ([(i,k),(i,j)] : List (Fin 3 × Fin 3)).toFinset = {(i,j),(i,k)} := by
      simp only [List.toFinset_cons,List.toFinset_nil]; exact Finset.insert_comm _ _ _
    rw [z] at sp cost size
    exact ⟨sp,by simpa using size,by rw [cost,mst_two]; norm_num⟩
  exact ⟨h _ _ _ (by decide) (by decide) (by decide) (by decide),
    h _ _ _ (by decide) (by decide) (by decide) (by decide),
    h _ _ _ (by decide) (by decide) (by decide) (by decide)⟩

theorem tied_eligible_can_be_absent {c : Table 3} (hb : IsBottleneck triangle c) :
    Eligible triangle c 0 1 ∧
    (∃ F, IsMST triangle F ∧ HasEdge F 0 1) ∧
    (∃ G, IsMST triangle G ∧ ¬ HasEdge G 0 1) := by
  have m : HasEdge ({(0,1),(0,2)} : Finset (Fin 3 × Fin 3)) 0 1 := Or.inl (by simp)
  exact ⟨every_mst_edge triangle_inj hb triangle_msts.1 m, ⟨_,triangle_msts.1,m⟩,
    ⟨_,triangle_msts.2.2,by simp [HasEdge]⟩⟩

end UltrametricPotentials.Network
