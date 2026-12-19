import MSTEdges
/-! Preserve the nominated edge in a minimum tree, including arbitrary ties. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Network
open Finset
variable {n : ℕ} {p : Sites n} {b : Table n} {i j : Fin n}
  {A : Group n} {L : ℝ} {es : List (Fin n × Fin n)} {F : Finset (Fin n × Fin n)}

theorem Record.realize (t : Record (siteDist p) A L es) :
    Spans A es.toFinset ∧ length (siteDist p) es.toFinset = L ∧
    (∀ e ∈ es.toFinset, e.1 ∈ A ∧ e.2 ∈ A) ∧ es.toFinset.card + 1 = A.card := by
  induction t with
  | one x =>
    refine ⟨?_,by simp [length],by simp,by simp⟩
    rintro B ⟨y,hy,m⟩ no
    rw [mem_singleton.mp hy] at m
    exact (no (singleton_subset_iff.mpr m)).elim
  | @grow S l xs x y _ hx hy ih =>
    obtain ⟨sp,eq,ends,count⟩ := ih
    have new : (x,y) ∉ xs.toFinset := fun h => hy (ends _ h).2
    rw [List.toFinset_cons]
    refine ⟨?_,?_,?_,?_⟩
    · intro B a o
      by_cases xa : x ∈ B
      · by_cases ya : y ∈ B
        · obtain ⟨e,m,h⟩ := sp B ⟨x,hx,xa⟩ (fun s => o (insert_subset ya s))
          exact ⟨e,mem_insert_of_mem m,h⟩
        exact ⟨(x,y),mem_insert_self _ _,.inl ⟨xa,ya⟩⟩
      by_cases ya : y ∈ B
      · exact ⟨(x,y),mem_insert_self _ _,.inr ⟨ya,xa⟩⟩
      obtain ⟨z,hz,az⟩ := a
      have zs : z ∈ S := (mem_insert.mp hz).resolve_left (fun e => ya (e ▸ az))
      obtain ⟨e,m,h⟩ := sp B ⟨z,zs,az⟩ (fun s => xa (s hx))
      exact ⟨e,mem_insert_of_mem m,h⟩
    · rw [length,sum_insert new,add_comm,← eq]; rfl
    · intro e m
      rcases mem_insert.mp m with rfl|m
      · exact ⟨mem_insert_of_mem hx,mem_insert_self _ _⟩
      exact ⟨mem_insert_of_mem (ends _ m).1,mem_insert_of_mem (ends _ m).2⟩
    rw [card_insert_of_not_mem new,card_insert_of_not_mem hy,count]

theorem extend_record (hp : Function.Injective p) (hb : IsBottleneck p b)
    (t : Record (siteDist p) A (heightSum b A) es) :
    ∃ xs, Record (siteDist p) univ (M p) xs ∧ ∀ e ∈ es, e ∈ xs := by
  have u := hb.toUltra hp
  suffices ∀ k : ℕ, ∀ (S : Group n) (ys : List (Fin n × Fin n)), n - S.card = k →
      Record (siteDist p) S (heightSum b S) ys →
      ∃ xs, Record (siteDist p) univ (M p) xs ∧ ∀ e ∈ ys, e ∈ xs from
    this _ A es rfl t
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S ys eq tr
    have ne := (records.mpr ⟨_,tr⟩).some
    by_cases full : S = univ
    · subst S
      obtain ⟨i,_⟩ := ne
      rw [M,plane_mst hp hb (Nat.zero_le i.val |>.trans_lt i.isLt)]
      exact ⟨ys,tr,fun _ h => h⟩
    have ss : S ⊂ univ := ⟨subset_univ _,fun h => full (Subset.antisymm (subset_univ _) h)⟩
    obtain ⟨x,hx,y,_,hy,e,best⟩ := plane_greedy hb S ne ss
    have more : Record (siteDist p) (insert y S) (heightSum b (insert y S)) ((x,y)::ys) := by
      rw [height_insert u hx best,← e]
      exact .grow x y tr hx hy
    have lt : S.card < n := by simpa using card_lt_card ss
    have dec : n - (insert y S).card < k := by rw [card_insert_of_not_mem hy]; omega
    obtain ⟨xs,t',sub⟩ := ih _ dec _ _ rfl more
    exact ⟨xs,t',fun e m => sub _ (List.mem_cons_of_mem _ m)⟩

theorem eligible_record (hp : Function.Injective p) (hb : IsBottleneck p b)
    (e : Eligible p b i j) :
    ∃ xs, Record (siteDist p) univ (M p) xs ∧ (i,j) ∈ xs := by
  have init : Record (siteDist p) {i} (heightSum b {i}) [] := by
    rw [height_one]; exact .one i
  have best : ∀ k ∈ ({i} : Group n), b i j ≤ b k j := by simp
  have seed : Record (siteDist p) (insert j {i}) (heightSum b (insert j {i})) [(i,j)] := by
    rw [height_insert (hb.toUltra hp) (mem_singleton_self i) best,← ((eligible_iff_length hb).mp e).2]
    exact .grow i j init (mem_singleton_self _) (by simpa using e.1.symm)
  obtain ⟨xs,tr,sub⟩ := extend_record hp hb seed
  exact ⟨xs,tr,sub _ (by simp)⟩

theorem eligible_in_mst (hp : Function.Injective p) (hb : IsBottleneck p b)
    (e : Eligible p b i j) : ∃ F, IsMST p F ∧ HasEdge F i j := by
  obtain ⟨xs,tr,m⟩ := eligible_record hp hb e
  obtain ⟨sp,c,_,size⟩ := tr.realize
  exact ⟨xs.toFinset,⟨sp,by simpa using size,c⟩,Or.inl (List.mem_toFinset.mpr m)⟩

theorem eligible_iff_mst (hp : Function.Injective p) (hb : IsBottleneck p b) (ne : i ≠ j) :
    Eligible p b i j ↔ ∃ F, IsMST p F ∧ HasEdge F i j :=
  ⟨eligible_in_mst hp hb,fun ⟨_,t,e⟩ => mst_edge_eligible hp hb t ne e⟩

def edgeUnion (p : Sites n) (E : Fin n → Fin n → Prop) : Set Plane :=
  {x | ∃ i j, i ≠ j ∧ E i j ∧ ∃ t ∈ Set.Icc (0:ℝ) 1, x = interpolate (p i) (p j) t}

theorem eligible_union (hp : Function.Injective p) (hb : IsBottleneck p b) :
    edgeUnion p (Eligible p b) = ⋃ F, ⋃ (_ : IsMST p F), edgeUnion p (HasEdge F) := by
  ext x
  simp only [Set.mem_iUnion,edgeUnion,Set.mem_setOf_eq]
  constructor
  · rintro ⟨i,j,ne,e,t⟩
    obtain ⟨F,h,m⟩ := eligible_in_mst hp hb e
    exact ⟨F,h,i,j,ne,m,t⟩
  · rintro ⟨F,h,i,j,ne,m,t⟩
    exact ⟨i,j,ne,mst_edge_eligible hp hb h ne m,t⟩

end UltrametricPotentials.Network
