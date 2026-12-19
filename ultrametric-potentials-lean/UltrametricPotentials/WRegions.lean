import WGrid
/-! From a filled polygon given by its planar boundary to a finite
convex assembly. The cells are closures of open sign chambers. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Wolenski
open Set
open scoped Classical
variable {R U : Region} {T : Finset Line}

def Border (T : Finset Line) (R : Region) :=
  ∀ x ∈ frontier R, ∃ l ∈ T, l.val x = 0

structure Filled (R : Region) : Prop where
  compact : IsCompact R
  connected : IsConnected R
  contracts : Contracts R
  full : R ⊆ closure (interior R)
  lines : ∃ T : Finset Line, Border T R

theorem Line.dense (l : Line) : Dense {x | l.val x ≠ 0} := by
  intro x
  by_cases e : l.val x = 0
  · rw [Metric.mem_closure_iff]
    intro ε pos
    have p := half_pos pos
    rcases l.proper with h|h
    · refine ⟨(x.1+ε/2,x.2),?_,?_⟩
      · change l.val _ ≠ 0
        have v := mul_ne_zero h p.ne'
        unfold val at e ⊢; dsimp
        intro bad; apply v; linarith
      simp [Prod.dist_eq,Real.dist_eq,abs_of_pos p,max_lt_iff,pos,half_lt_self pos]
    refine ⟨(x.1,x.2+ε/2),?_,?_⟩
    · change l.val _ ≠ 0
      have v := mul_ne_zero h p.ne'
      unfold val at e ⊢; dsimp
      intro bad; apply v; linarith
    simp [Prod.dist_eq,Real.dist_eq,abs_of_pos p,max_lt_iff,pos,half_lt_self pos]
  exact subset_closure e

theorem dense_generic (T : Finset Line) : Dense {x | ∀ l ∈ T, l.val x ≠ 0} := by
  rw [dense_iff_inter_open]
  induction T using Finset.induction_on with
  | empty => simp
  | @insert l T _ ih =>
    intro U o n
    have op : IsOpen {x | l.val x ≠ 0} := isOpen_ne_fun l.cont continuous_const
    obtain ⟨x,⟨m,r⟩,h⟩ := ih _ (o.inter op) (dense_iff_inter_open.mp l.dense U o n)
    exact ⟨x,m,fun i hi => (Finset.mem_insert.mp hi).elim
      (fun e => e.symm ▸ r) (h i)⟩

def chamber (T σ : Finset Line) : Region :=
  {x | ∀ l ∈ T, if l ∈ σ then l.val x < 0 else 0 < l.val x}

theorem chamber_convex (T σ : Finset Line) : Convex ℝ (chamber T σ) := by
  rw [convex_iff_segment_subset]
  intro x hx y hy z hz
  obtain ⟨t,ht,rfl⟩ := EligibleGraph.mem_segment_iff.mp hz
  intro l hl
  have a := hx l hl
  have b := hy l hl
  rw [l.interp]
  by_cases e : l ∈ σ
  · rw [if_pos e] at a b ⊢
    rcases le_total (l.val x) (l.val y) with le|le <;> nlinarith [ht.1,ht.2]
  rw [if_neg e] at a b ⊢
  rcases le_total (l.val x) (l.val y) with le|le <;> nlinarith [ht.1,ht.2]

theorem away (closed : IsClosed R) (pre : IsPreconnected U)
    (avoid : ∀ x ∈ U, x ∉ frontier R) (m : (U ∩ R).Nonempty) : U ⊆ R := by
  have sub : U ⊆ interior R ∪ Rᶜ := by
    intro x hx
    by_cases e : x ∈ R
    · exact .inl (Classical.byContradiction fun no => avoid x hx ⟨subset_closure e,no⟩)
    exact .inr e
  obtain ⟨x,hx,r⟩ := m
  exact (pre.subset_left_of_subset_union isOpen_interior closed.isOpen_compl
    (disjoint_left.mpr fun _ a b => b (interior_subset a))
    sub ⟨x,hx,(sub hx).resolve_right fun no => no r⟩).trans interior_subset

theorem chamber_side (T σ : Finset Line) (l : Line) (m : l ∈ T) :
    l.side (closure (chamber T σ)) := by
  by_cases e : l ∈ σ
  · left
    have h : chamber T σ ⊆ {x | l.val x ≤ 0} := by
      intro x hx; exact le_of_lt (by simpa only [if_pos e] using hx l m)
    exact fun _ h' => closure_minimal h (isClosed_le l.cont continuous_const) h'
  right
  have h : chamber T σ ⊆ {x | 0 ≤ l.val x} := by
    intro x hx; exact le_of_lt (by simpa only [if_neg e] using hx l m)
  exact fun _ h' => closure_minimal h (isClosed_le continuous_const l.cont) h'

def regions (R : Region) (T : Finset Line) : Family :=
  (T.powerset.filter fun σ => (chamber T σ ∩ R).Nonempty).image
    (fun σ => closure (chamber T σ))

theorem regions_good (closed : IsCompact R) (border : Border T R)
    (m : U ∈ regions R T) : U ⊆ R ∧ IsCompact U ∧ U.Nonempty ∧ Convex ℝ U := by
  obtain ⟨σ,h,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨_,n⟩ := Finset.mem_filter.mp h
  have cv := chamber_convex T σ
  have sub : closure (chamber T σ) ⊆ R := by
    apply closure_minimal _ closed.isClosed
    refine away closed.isClosed cv.isPreconnected ?_ n
    intro x hx r
    obtain ⟨l,w,e⟩ := border x r
    have a := hx l w
    simp [e] at a
  exact ⟨sub,closed.of_isClosed_subset isClosed_closure sub,
    (n.mono inter_subset_left).mono subset_closure,cv.closure⟩

theorem regions_grid (closed : IsCompact R) (border : Border T R) : Grid (regions R T) := by
  refine ⟨fun _ m => (regions_good closed border m).2,?_⟩
  intro U m V n ne
  obtain ⟨σ,h,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨τ,k,rfl⟩ := Finset.mem_image.mp n
  obtain ⟨hs,x,hx,_⟩ := Finset.mem_filter.mp h
  obtain ⟨ht,y,hy,_⟩ := Finset.mem_filter.mp k
  have diff : ∃ l ∈ T, ¬(l ∈ σ ↔ l ∈ τ) := by
    by_contra! eq
    have e : σ = τ := Finset.ext fun l =>
      ⟨fun p => (eq l (Finset.mem_powerset.mp hs p)).mp p,
       fun p => (eq l (Finset.mem_powerset.mp ht p)).mpr p⟩
    exact ne (by rw [e])
  obtain ⟨l,ml,diff⟩ := diff
  refine ⟨l,?_,?_⟩
  · intro W mw
    obtain ⟨ρ,_,rfl⟩ := Finset.mem_image.mp mw
    exact chamber_side T ρ l ml
  have p := hx l ml
  have q := hy l ml
  intro sides
  have no := sides.imp
    (fun f => And.intro (f x (.inl (subset_closure hx))) (f y (.inr (subset_closure hy))))
    (fun f => And.intro (f x (.inl (subset_closure hx))) (f y (.inr (subset_closure hy))))
  by_cases s : l ∈ σ <;> by_cases t : l ∈ τ <;> simp [s,t] at diff p q <;>
    rcases no with a|a <;> linarith [a.1,a.2]

theorem Filled.built (h : Filled R) : Built R := by
  obtain ⟨T,b⟩ := h.lines
  have g := regions_grid h.compact b
  refine grid_built g ⟨h.compact,h.connected,?_⟩ h.contracts
  let Z := (↑(regions R T) : Set Region)
  have closed : IsClosed (⋃₀ Z) :=
    ((regions R T).finite_toSet.isCompact_sUnion fun _ m => (g.good _ m).1).isClosed
  have sub : interior R ∩ {x | ∀ l ∈ T, l.val x ≠ 0} ⊆ ⋃₀ Z := by
    intro x hx
    let σ := T.filter fun l => l.val x < 0
    have m : x ∈ chamber T σ := by
      intro l hl
      by_cases e : l.val x < 0
      · rw [if_pos (show l ∈ σ from Finset.mem_filter.mpr ⟨hl,e⟩)]; exact e
      rw [if_neg (show l ∉ σ from fun m => e (Finset.mem_filter.mp m).2)]
      exact lt_of_le_of_ne (le_of_not_gt e) (hx.2 l hl).symm
    refine ⟨closure (chamber T σ),?_,subset_closure m⟩
    exact Finset.mem_image.mpr ⟨σ,Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),x,m,interior_subset hx.1⟩,rfl⟩
  have inside : interior R ⊆ ⋃₀ Z := fun x hx => closure_minimal sub closed
    (isOpen_interior.inter_closure ⟨hx,dense_generic T x⟩)
  intro x hx
  obtain ⟨W,m,w⟩ := closure_minimal inside closed (h.full hx)
  exact ⟨W,m,w,(regions_good h.compact b m).1⟩
end UltrametricPotentials.Wolenski
