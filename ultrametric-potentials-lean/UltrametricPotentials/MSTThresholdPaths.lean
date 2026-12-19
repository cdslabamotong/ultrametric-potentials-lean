import MSTExamples

/-! Section 7. At every scale an arbitrary minimum tree retains the
components of the full graph. To keep track of its actual edges, charge
one extra unit to every pair outside the given tree. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Network
open Finset
open scoped Classical
variable {n : ℕ} {p : Sites n} {b : Table n} {F : Finset (Fin n × Fin n)}
  {A : Group n} {L t : ℝ} {i j : Fin n}

def penalizedCost (p : Sites n) (F : Finset (Fin n × Fin n)) (i j : Fin n) : ℝ :=
  if HasEdge F i j then siteDist p i j else siteDist p i j + 1

def ShortPath (p : Sites n) (F : Finset (Fin n × Fin n)) (t : ℝ) :=
  Relation.ReflTransGen (fun x y => HasEdge F x y ∧ siteDist p x y ≤ t)

theorem penalizedCost_dom (hb : IsBottleneck p b) (x y : Fin n) :
    b x y ≤ penalizedCost p F x y := by
  unfold penalizedCost
  split
  · exact direct_le hb _ _
  exact (direct_le hb x y).trans (le_add_of_nonneg_right zero_le_one)

theorem short_path_of_tight (hp : Function.Injective p) (hb : IsBottleneck p b)
    (tr : Tree (penalizedCost p F) A L) (eq : L = heightSum b A) :
    ∀ i ∈ A, ∀ j ∈ A, b i j ≤ t → ShortPath p F t i j := by
  have u := hb.toUltra hp
  induction tr with
  | one x =>
    intro i hi j hj _
    rw [mem_singleton.mp hi,mem_singleton.mp hj]
    exact .refl
  | @grow A l x y pre hx hy ih =>
    obtain ⟨k,hk,m⟩ := exists_min_image A (fun a => b a y) ⟨x,hx⟩
    have old := tree_lower u (penalizedCost_dom hb) pre
    have lo := m x hx
    have up := penalizedCost_dom (F:=F) hb x y
    rw [height_insert u hk m] at eq
    have rec := ih (by linarith only [old,lo,up,eq])
    have tight : penalizedCost p F x y = b k y := by linarith only [old,lo,up,eq]
    have mem : HasEdge F x y := by
      by_contra no
      rw [penalizedCost, if_neg no] at tight
      linarith only [tight,lo,direct_le hb x y]
    rw [penalizedCost, if_pos mem] at tight
    intro i hi j hj short
    rcases mem_insert.mp hi with rfl|him <;> rcases mem_insert.mp hj with rfl|hjm
    · exact .refl
    · have h : siteDist p i x ≤ t := by
        rw [siteDist, e_symm, ← show siteDist p x i = euclidean (p x) (p i) from rfl, tight]
        exact (m j hjm).trans ((u.symm j i).le.trans short)
      have step : ShortPath p F t i x := .single ⟨Or.symm mem,h⟩
      exact step.trans (rec x hx j hjm ((u.tri x i j).trans
        (max_le ((u.symm x i).le.trans ((direct_le hb i x).trans h)) short)))
    · have h := tight.le.trans ((m i him).trans short)
      exact .tail (rec i him x hx ((u.tri i j x).trans
        (max_le short ((u.symm j x).le.trans ((direct_le hb x j).trans h))))) ⟨mem,h⟩
    exact rec i him j hjm short

theorem mst_components (hp : Function.Injective p) (hb : IsBottleneck p b)
    (tr : IsMST p F) (ht : 0 ≤ t) (i j : Fin n) :
    ShortPath p F t i j ↔ Reach p (t^2) i j := by
  rw [← hb.threshold i j _ (sq_nonneg t),sq_le_sq₀ (hb.nonneg i j) ht]
  have u := hb.toUltra hp
  constructor
  · intro path
    induction path with
    | refl => rw [u.diag]; exact ht
    | @tail x y _ step ih =>
      exact (u.tri i x y).trans (max_le ih ((direct_le hb x y).trans step.2))
  have symm : ∀ x y, penalizedCost p F x y = penalizedCost p F y x := by
    intro x y
    unfold penalizedCost siteDist HasEdge
    rw [or_comm,e_symm]
  have nn : ∀ x y, 0 ≤ penalizedCost p F x y :=
    fun x y => (hb.nonneg x y).trans (penalizedCost_dom hb x y)
  obtain ⟨A,l,s,t',le⟩ := tr.1.prune ⟨i,mem_univ _⟩ symm nn
  have all : A = univ := eq_univ_of_forall fun a => s (mem_univ _)
  subst A
  have cost : length (penalizedCost p F) F = length (siteDist p) F := by
    apply sum_congr rfl
    intro e he
    exact if_pos (show HasEdge F e.1 e.2 from Or.inl he)
  rw [cost,tr.2.2,M,plane_mst hp hb (Nat.zero_le i.val |>.trans_lt i.isLt)] at le
  exact short_path_of_tight hp hb t' (le.antisymm (tree_lower u (penalizedCost_dom hb) t'))
    i (mem_univ _) j (mem_univ _)

end UltrametricPotentials.Network
