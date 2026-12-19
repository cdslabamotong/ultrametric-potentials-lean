import CompactTiles
/-! Edges of recursive polygon subdivisions are noncrossing and have the
interval and splitting properties needed by the indexed model. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Realize
open Intrinsic Perturb Vary Collapse Present Reduce Finset
open scoped Classical
variable {n i j k l m r a b c d : ℕ} {K H : Faces} {A B I J : Finset ℕ}
    {x y : Node} {p : Config} {T : Pattern n} {t : ℝ}

def Link (K : Faces) (i j : ℕ) : Prop :=
  i < j ∧ ∃ A ∈ K, i ∈ A ∧ j ∈ A

theorem no_cross (s : Splits l r K)
    (hA : A ∈ K) (hB : B ∈ K) (ai : i ∈ A) (aj : j ∈ A) (ba : a ∈ B) (bb : b ∈ B)
    (u : i < a) (v : a < j) (w : j < b) : False := by
  induction s with
  | side => simp at hA
  | @cut l m r K H lm mr L R x y =>
    rcases mem_insert.mp hA with e|hA
    · subst A
      simp only [mem_insert,mem_singleton] at ai aj
      rcases mem_insert.mp hB with e|hB
      · subst B
        simp only [mem_insert,mem_singleton] at ba bb
        omega
      rcases mem_union.mp hB with g|g
      · have := L.indices g ba; have := L.indices g bb; omega
      have := R.indices g ba; have := R.indices g bb; omega
    rcases mem_insert.mp hB with e|hB
    · subst B
      simp only [mem_insert,mem_singleton] at ba bb
      rcases mem_union.mp hA with g|g
      · have := L.indices g ai; have := L.indices g aj; omega
      have := R.indices g ai; have := R.indices g aj; omega
    rcases mem_union.mp hA with h|h <;> rcases mem_union.mp hB with g|g
    · exact x h g
    · have := L.indices h aj; have := R.indices g ba; omega
    · have := R.indices h ai; have := L.indices g ba; omega
    exact y h g

theorem confines (s : Splits l r K) (h : Link K i j) (m : B ∈ K)
    (ha : a ∈ B) (u : i < a) (v : a < j) (hb : b ∈ B) : i ≤ b ∧ b ≤ j := by
  obtain ⟨_,A,g,ai,aj⟩ := h
  exact ⟨le_of_not_gt (fun z => no_cross s m g hb ha ai aj z u v),
    le_of_not_gt (fun z => no_cross s g m ai aj ha hb u v z)⟩

theorem base_face (s : Splits l r K) (large : l+1 < r) :
    ∃ m, l < m ∧ m < r ∧ {l,m,r} ∈ K := by
  cases s with
  | side => omega
  | cut lm mr _ _ => exact ⟨_,lm,mr,mem_insert_self _ _⟩

theorem link_face (s : Splits l r K) (h : Link K i j) (large : i+1 < j) :
    ∃ m, i < m ∧ m < j ∧ {i,m,j} ∈ K := by
  induction s with
  | side => obtain ⟨_,A,m,_⟩ := h; simp at m
  | @cut l m r K H lm mr L R x y =>
    have left (z : ∃ c, i < c ∧ c < j ∧ {i,c,j} ∈ K) :
        ∃ c, i < c ∧ c < j ∧ {i,c,j} ∈ insert {l,m,r} (K ∪ H) := by
      obtain ⟨c,e,f,g⟩ := z
      exact ⟨c,e,f,mem_insert_of_mem (mem_union_left _ g)⟩
    have right (z : ∃ c, i < c ∧ c < j ∧ {i,c,j} ∈ H) :
        ∃ c, i < c ∧ c < j ∧ {i,c,j} ∈ insert {l,m,r} (K ∪ H) := by
      obtain ⟨c,e,f,g⟩ := z
      exact ⟨c,e,f,mem_insert_of_mem (mem_union_right _ g)⟩
    obtain ⟨ij,A,g,ai,aj⟩ := h
    rcases mem_insert.mp g with e|g
    · subst A
      simp only [mem_insert,mem_singleton] at ai aj
      have z : i=l ∧ j=r ∨ i=l ∧ j=m ∨ i=m ∧ j=r := by omega
      rcases z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨_,lm,mr,mem_insert_self _ _⟩
      · exact left (base_face L large)
      exact right (base_face R large)
    rcases mem_union.mp g with g|g
    · exact left (x ⟨ij,A,g,ai,aj⟩)
    exact right (y ⟨ij,A,g,ai,aj⟩)

theorem face_card (s : Splits l r K) (g : A ∈ K) : A.card = 3 := by
  obtain ⟨_,_,_,_,x,y,_,rfl⟩ := s.face g
  simp [x.ne,y.ne,(x.trans y).ne]

theorem third_corner (s : Splits l r K) (g : A ∈ K) (ij : i < j) (a : i ∈ A) (b : j ∈ A) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ A = {i,j,k} := by
  have sub : ({i,j} : Finset ℕ) ⊆ A := by intro u hu; simp only [mem_insert,mem_singleton] at hu; rcases hu with rfl|rfl <;> assumption
  have card := face_card s g
  have proper : ({i,j} : Finset ℕ) ⊂ A :=
    Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => by rw [← eq] at card; simp [ij.ne] at card⟩
  obtain ⟨k,hk,out⟩ := exists_of_ssubset proper
  simp only [mem_insert,mem_singleton,not_or] at out
  exact ⟨k,out.1,out.2,(eq_of_subset_of_card_le
    (by intro u hu; simp only [mem_insert,mem_singleton] at hu; rcases hu with rfl|rfl|rfl <;> assumption) (by simp [card,ij.ne,Ne.symm out.1,Ne.symm out.2])).symm⟩

theorem third_sides (s : Splits l r K) (ha : ({i,j,a} : Finset ℕ) ∈ K)
    (hb : ({i,j,b} : Finset ℕ) ∈ K) (ij : i < j) (ai : a ≠ i) (aj : a ≠ j)
    (bi : b ≠ i) (bj : b ≠ j) (ne : a ≠ b) :
    (i < a ∧ a < j) ↔ ¬ (i < b ∧ b < j) := by
  have both (k t : ℕ) (hk : ({i,j,k} : Finset ℕ) ∈ K) (ht : ({i,j,t} : Finset ℕ) ∈ K)
      (ki : k ≠ i) (kj : k ≠ j) (ti : t ≠ i) (tj : t ≠ j) (lt : k < t) :
      (i < k ∧ k < j) ↔ ¬ (i < t ∧ t < j) := by
    have z (x y u v : ℕ) (hx : x ∈ ({i,j,k} : Finset ℕ)) (hy : y ∈ ({i,j,k} : Finset ℕ))
        (hu : u ∈ ({i,j,t} : Finset ℕ)) (hv : v ∈ ({i,j,t} : Finset ℕ)) :
        ¬ (x < u ∧ u < y ∧ y < v) :=
      fun h => no_cross s hk ht hx hy hu hv h.1 h.2.1 h.2.2
    have e₁ := z k j i t (by simp) (by simp) (by simp) (by simp)
    have e₂ := z i k j t (by simp) (by simp) (by simp) (by simp)
    have e₃ := z k i t j (by simp) (by simp) (by simp) (by simp)
    have e₄ : ¬ (i < k ∧ k < t ∧ t < j) := fun h =>
      no_cross s ht hk (i:=i) (j:=t) (a:=k) (b:=j)
        (by simp) (by simp) (by simp) (by simp) h.1 h.2.1 h.2.2
    omega
  rcases lt_or_gt_of_ne ne with h|h
  · exact both a b ha hb ai aj bi bj h
  have z := both b a hb ha bi bj ai aj h
  omega

end UltrametricPotentials.Moments.Realize
