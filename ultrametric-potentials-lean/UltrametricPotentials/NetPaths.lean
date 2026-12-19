import NetPlane
/-! Connect the cut and path definitions and show that arbitrary
finite networks and leaf-built trees give the same infimum. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace UltrametricPotentials.Network
open Finset
open scoped Classical
variable {n m : ℕ} {b : Table n} {i j k : Fin n} {r : ℝ}

variable {X : Type*} {T : Finset X} {E : Finset (X × X)}

def linked (E : Finset (X × X)) :=
  Relation.ReflTransGen (fun x y => (x,y) ∈ E ∨ (y,x) ∈ E)

theorem paths_iff : Spans T E ↔ ∀ x ∈ T, ∀ y ∈ T, linked E x y := by
  constructor
  · intro sp x hx y hy
    let V := T ∪ E.image Prod.fst ∪ E.image Prod.snd
    let A := V.filter (linked E x)
    have start : x ∈ A :=
      mem_filter.mpr ⟨mem_union_left _ (mem_union_left _ hx),.refl⟩
    by_contra no
    have out : ¬T ⊆ A := fun s => no (mem_filter.mp (s hy)).2
    obtain ⟨⟨i,j⟩,m,h⟩ := sp A ⟨x,hx,start⟩ out
    have im : i ∈ V := mem_union_left _ (mem_union_right _ (mem_image_of_mem Prod.fst m))
    have jm : j ∈ V := mem_union_right _ (mem_image_of_mem Prod.snd m)
    rcases h with ⟨a,c⟩|⟨a,c⟩
    · exact c (mem_filter.mpr ⟨jm,.tail (mem_filter.mp a).2 (Or.inl m)⟩)
    exact c (mem_filter.mpr ⟨im,.tail (mem_filter.mp a).2 (Or.inr m)⟩)
  rintro h A ⟨x,hx,m⟩ no
  obtain ⟨y,hy,o⟩ := not_subset.mp no
  obtain ⟨i,j,hi,hj,a⟩ := EligibleGraph.exit_step (P := fun k => k ∈ A)
    (h x hx y hy) m o
  rcases a with a|a
  · exact ⟨(i,j),a,.inl ⟨hi,hj⟩⟩
  exact ⟨(j,i),a,.inr ⟨hi,hj⟩⟩

variable [DecidableEq X] {d : X → X → ℝ} {L : ℝ}

theorem realize_tree (t : Tree d T L) :
    ∃ E, Spans T E ∧ length d E = L ∧
      (∀ e ∈ E, e.1 ∈ T ∧ e.2 ∈ T) ∧ E.card + 1 = T.card := by
  induction t with
  | one x =>
    refine ⟨∅,?_,by simp [length],by simp,by simp⟩
    rintro A ⟨y,hy,ya⟩ no
    rw [mem_singleton.mp hy] at ya
    exact (no (singleton_subset_iff.mpr ya)).elim
  | @grow S l x y _ hx hy ih =>
    obtain ⟨F,sp,eq,ends,count⟩ := ih
    have new : (x,y) ∉ F := fun h => hy (ends _ h).2
    refine ⟨insert (x,y) F,?_,?_,?_,?_⟩
    · intro A a o
      by_cases xa : x ∈ A
      · by_cases ya : y ∈ A
        · obtain ⟨e,m,h⟩ := sp A ⟨x,hx,xa⟩ (fun s => o (insert_subset ya s))
          exact ⟨e,mem_insert_of_mem m,h⟩
        exact ⟨(x,y),mem_insert_self _ _,.inl ⟨xa,ya⟩⟩
      by_cases ya : y ∈ A
      · exact ⟨(x,y),mem_insert_self _ _,.inr ⟨ya,xa⟩⟩
      obtain ⟨z,hz,az⟩ := a
      have zs := (mem_insert.mp hz).resolve_left (fun e => ya (e ▸ az))
      obtain ⟨e,m,h⟩ := sp A ⟨z,zs,az⟩ (fun s => xa (s hx))
      exact ⟨e,mem_insert_of_mem m,h⟩
    · rw [length,sum_insert new,add_comm,← eq]; rfl
    · intro e m
      rcases mem_insert.mp m with rfl|m
      · exact ⟨mem_insert_of_mem hx,mem_insert_self _ _⟩
      exact ⟨mem_insert_of_mem (ends _ m).1,mem_insert_of_mem (ends _ m).2⟩
    rw [card_insert_of_not_mem new,card_insert_of_not_mem hy,count]

theorem steiner_trees (ne : T.Nonempty) (sym : ∀ x y, d x y = d y x)
    (nn : ∀ x y, 0 ≤ d x y) :
    steiner d T = sInf {l | ∃ U, T ⊆ U ∧ Tree d U l} := by
  have someTree : Spans T (T ×ˢ T) := by
    rw [paths_iff]
    exact fun _ hx _ hy => .single (.inl (mem_product.mpr ⟨hx,hy⟩))
  obtain ⟨U,l,s,t,_⟩ := someTree.prune ne sym nn
  have lo : BddBelow {c | ∃ F, Spans T F ∧ c = length d F} := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,_,rfl⟩
    exact sum_nonneg fun _ _ => nn _ _
  have lt : BddBelow {c | ∃ W, T ⊆ W ∧ Tree d W c} := by
    refine ⟨0,?_⟩
    rintro c ⟨_,_,q⟩
    obtain ⟨F,_,e,_⟩ := realize_tree q
    rw [← e]
    exact sum_nonneg fun _ _ => nn _ _
  apply le_antisymm
  · refine le_csInf (show {c | ∃ W, T ⊆ W ∧ Tree d W c}.Nonempty from ⟨l,U,s,t⟩) ?_
    rintro c ⟨W,s',q⟩
    obtain ⟨F,sp,e,_⟩ := realize_tree q
    exact csInf_le lo ⟨F,sp.mono s',e.symm⟩
  apply steiner_lower
  intro F sp
  obtain ⟨W,c,w,q,a⟩ := sp.prune ne sym nn
  exact (csInf_le lt ⟨W,w,q⟩).trans a

theorem spanning_minimum {p : Sites n} (hp : Function.Injective p) (hn : 0 < n) :
    IsLeast {l | ∃ F, Spans (univ : Group n) F ∧ l = length (siteDist p) F} (M p) := by
  obtain ⟨b,hb⟩ := exists_bottleneck p
  have ne : (univ : Group n).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  rw [M,plane_mst hp hb hn]
  obtain ⟨F,sp,e,_⟩ := realize_tree (prim (hb.toUltra hp) (plane_greedy hb) ne)
  refine ⟨⟨F,sp,e.symm⟩,?_⟩
  rintro _ ⟨G,g,rfl⟩
  obtain ⟨U,l,h,t,a⟩ := g.prune (d := siteDist p) ne
    (fun _ _ => e_symm _ _) (fun _ _ => e_nonneg _ _)
  have eq : U = univ := eq_univ_of_forall fun x => h (mem_univ x)
  subst U
  exact (tree_lower (hb.toUltra hp) (direct_le hb) t).trans a

end UltrametricPotentials.Network
