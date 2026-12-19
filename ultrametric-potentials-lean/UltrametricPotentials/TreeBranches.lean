import DualForest

/-! Rooted branches in a finite portion of a forest. The root is
the only vertex allowed to have neighbors outside the portion. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Assembly
open Delaunay Dual Finset
open scoped Classical
open Relation SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {U : Finset V} {a b c x y z : V}

def Via (G : SimpleGraph V) (U : Finset V) : V → V → Prop :=
  ReflTransGen (fun x y => G.Adj x y ∧ y ∈ U)

theorem Via.last (h : Via G U a x) (m : a ∈ U) : x ∈ U := by
  rcases ReflTransGen.cases_tail h with rfl|⟨_,_,_,s⟩
  · exact m
  exact s

structure Piece (G : SimpleGraph V) (U : Finset V) (a : V) : Prop where
  root : a ∈ U
  paths : ∀ x ∈ U, Via G U a x
  exit : ∀ ⦃x y⦄, x ∈ U → G.Adj x y → y ∉ U → x = a

def branch (G : SimpleGraph V) (U : Finset V) (a b : V) : Finset V :=
  (U.erase a).filter (Via G (U.erase a) b)

theorem mem_branch : x ∈ branch G U a b ↔
    (x ≠ a ∧ x ∈ U) ∧ Via G (U.erase a) b x := by
  simp only [branch,mem_filter,mem_erase]

theorem branch_start (m : b ∈ U) (e : G.Adj a b) : b ∈ branch G U a b :=
  mem_branch.mpr ⟨⟨e.ne.symm,m⟩,ReflTransGen.refl⟩

theorem branch_sub (G : SimpleGraph V) (U : Finset V) (a b : V) : branch G U a b ⊆ U :=
  fun _ h => (mem_branch.mp h).1.2

theorem branch_smaller (m : a ∈ U) (G : SimpleGraph V) (b : V) : branch G U a b ⊂ U :=
  Finset.ssubset_iff_subset_ne.mpr ⟨branch_sub _ _ _ _,fun eq =>
    (mem_branch.mp (show a ∈ branch G U a b by rw [eq]; exact m)).1.1 rfl⟩

theorem branch_continue (s : x ∈ branch G U a b) (e : G.Adj x y)
    (ne : y ≠ a) (m : y ∈ U) : y ∈ branch G U a b :=
  mem_branch.mpr ⟨⟨ne,m⟩,ReflTransGen.tail (mem_branch.mp s).2 ⟨e,mem_erase.mpr ⟨ne,m⟩⟩⟩

/-- Paths confined away from a avoid every edge incident to a. -/
theorem Via.avoid (h : Via G (U.erase a) b x) (ne : b ≠ a) (c : V) :
    (G.deleteEdges {s(a,c)}).Reachable b x := by
  induction h with
  | refl => exact .refl _
  | @tail x y path step ih =>
    have d : x ≠ a := by
      rcases path.cases_tail with rfl|⟨_,_,_,m⟩
      · exact ne
      exact (mem_erase.mp m).1
    have q := (mem_erase.mp step.2).1
    apply ih.trans
    apply SimpleGraph.Adj.reachable
    refine deleteEdges_adj.mpr ⟨step.1,?_⟩
    rw [Set.mem_singleton_iff,Sym2.eq_iff]
    exact fun r => r.elim (fun t => d t.1) (fun t => q t.2)

/-- Distinct neighbors of a lie in disjoint branches because every
edge of a forest is a bridge. -/
theorem branch_unique (ac : G.IsAcyclic) (e : G.Adj a b) (d : G.Adj a c)
    (l : x ∈ branch G U a b) (r : x ∈ branch G U a c) : b = c := by
  by_contra ne
  have bridge := isAcyclic_iff_forall_adj_isBridge.mp ac e
  have step : (G.deleteEdges {s(a,b)}).Adj a c := by
    apply deleteEdges_adj.mpr
    exact ⟨d,by simp [Sym2.eq_iff,Ne.symm ne,e.ne]⟩
  have u := (mem_branch.mp l).2.avoid e.ne.symm b
  have v := (mem_branch.mp r).2.avoid d.ne.symm b
  exact (isBridge_iff.mp bridge).2 ((step.reachable.trans v).trans u.symm)

theorem Piece.cover (t : Piece G U a) (m : x ∈ U) :
    x = a ∨ ∃ b ∈ U, G.Adj a b ∧ x ∈ branch G U a b := by
  have path := t.paths x m
  clear m
  induction path with
  | refl => exact .inl rfl
  | @tail y z _ h ih =>
    by_cases za : z = a
    · exact .inl za
    right
    rcases ih with rfl|⟨b,hb,e,v⟩
    · exact ⟨z,h.2,h.1,branch_start h.2 h.1⟩
    exact ⟨b,hb,e,branch_continue v h.1 za h.2⟩

theorem Piece.outside (t : Piece G U a) (s : x ∈ branch G U a b)
    (e : G.Adj x y) (m : y ∉ branch G U a b) : y = a := by
  obtain ⟨ne,h⟩ := (mem_branch.mp s).1
  by_contra d
  exact m (branch_continue s e d (by_contra fun l => ne (t.exit h e l)))

theorem Piece.child (t : Piece G U a) (ac : G.IsAcyclic)
    (m : b ∈ U) (e : G.Adj a b) : Piece G (branch G U a b) b := by
  refine ⟨branch_start m e,?_,?_⟩
  · intro x s
    have path := (mem_branch.mp s).2
    clear s
    induction path with
    | refl => exact ReflTransGen.refl
    | @tail x y path h ih =>
      exact ReflTransGen.tail ih ⟨h.1,mem_branch.mpr
        ⟨mem_erase.mp h.2,ReflTransGen.tail path h⟩⟩
  intro x y s d no
  have eq := t.outside s d no
  subst y
  exact branch_unique ac d.symm e (branch_start (branch_sub G U a b s) d.symm) s

/-- Descend along a branch until the only possible neighbor is the parent. -/
theorem Piece.leaf (t : Piece G U a) (ac : G.IsAcyclic)
    (outside : ∀ x y, G.Adj a x → x ∉ U → G.Adj a y → y ∉ U → x = y) :
    ∃ x ∈ U, ∀ y z, G.Adj x y → G.Adj x z → y = z := by
  induction U using Finset.strongInductionOn generalizing a with
  | _ U ih =>
    by_cases h : ∃ b ∈ U, G.Adj a b
    · obtain ⟨b,m,e⟩ := h
      have sub := t.child ac m e
      obtain ⟨x,s,u⟩ := ih _ (branch_smaller t.root G b) sub
        (fun _ _ d no c o => (t.outside sub.root d no).trans (t.outside sub.root c o).symm)
      exact ⟨x,branch_sub G U a b s,u⟩
    exact ⟨a,t.root,fun y z d e =>
      outside y z d (fun m => h ⟨y,m,d⟩) e (fun m => h ⟨z,m,e⟩)⟩

variable [Fintype V]

theorem whole (C : G.ConnectedComponent) (m : a ∈ C.supp) :
    Piece G C.supp.toFinset a := by
  refine ⟨Set.mem_toFinset.mpr m,?_,?_⟩
  · intro x hx
    have e := (C.mem_supp_iff a).mp m
    have d := (C.mem_supp_iff x).mp (Set.mem_toFinset.mp hx)
    have path := (G.reachable_iff_reflTransGen a x).mp
      (SimpleGraph.ConnectedComponent.eq.mp (e.trans d.symm))
    clear hx d
    induction path with
    | refl => exact ReflTransGen.refl
    | @tail y z _ h ih =>
      have q := Via.last ih (Set.mem_toFinset.mpr m)
      exact ReflTransGen.tail ih ⟨h,Set.mem_toFinset.mpr
        ((C.mem_supp_congr_adj h).mp (Set.mem_toFinset.mp q))⟩
  intro x y hx h hy
  exact (hy (Set.mem_toFinset.mpr ((C.mem_supp_congr_adj h).mp (Set.mem_toFinset.mp hx)))).elim

theorem leaf_exists (ac : G.IsAcyclic) (C : G.ConnectedComponent) :
    ∃ x ∈ C.supp, ∀ y z, G.Adj x y → G.Adj x z → y = z := by
  obtain ⟨a,m⟩ := C.nonempty_supp
  obtain ⟨x,h,u⟩ := (whole C m).leaf ac (fun _ _ e d _ _ =>
    (d (Set.mem_toFinset.mpr ((C.mem_supp_congr_adj e).mp m))).elim)
  exact ⟨x,Set.mem_toFinset.mp h,u⟩

end UltrametricPotentials.Assembly
