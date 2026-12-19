import ArmEncoding
/-! Glue charts on the abstract complex, without making any identifications
solely on account of overlaps in the development. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Reduce
open Intrinsic Perturb Vary
open scoped Classical
variable {α : Type} {Y : Type*} [MetricSpace Y] {p : α → Plane} {a b c d : α}
  {k t : ℝ} {f g : Plane → Y}

open Collapse Present Finset
variable {n i j l r m : ℕ} {K H : Faces} {I J : Finset ℕ} {x y : Node}
  {A B : Arm α} {ι : ℕ → α} {q : Config} {Q : Rule α Y} {F G : Node → Y}

omit [MetricSpace Y] in
def Writes (q : Config) (n i j : ℕ) (F : Node → Y) (f : Plane → Y) :=
  ∀ x ∈ simplex {i,j}, F x = f (position q n x)

def Local (q : Config) (n : ℕ) (k : ℝ) (K : Faces) (F : Node → Y) :=
  ∀ I ∈ K, ∀ x ∈ simplex I, ∀ y ∈ simplex I,
    dist (F x) (F y) ≤ k * length (position q n x) (position q n y)

omit [MetricSpace Y] in
def Trace (ι : ℕ → α) (q : Config) (n : ℕ) (Q : Rule α Y) (F : Node → Y) (i j : ℕ) :=
  ∃ g, Q (ι i) (ι j) g ∧ Writes q n i j F g

structure Canvas (ι : ℕ → α) (q : Config) (n : ℕ) (k : ℝ) (Q : Rule α Y)
    (K : Faces) (l r : ℕ) (F : Node → Y) (f : Plane → Y) : Prop where
  base : Writes q n l r F f
  cells : Local q n k K F
  sides : ∀ i, l ≤ i → i < r → Trace ι q n Q F i (i+1)

def block (l r : ℕ) := simplex (Icc l r)

theorem block_sub (lm : l ≤ m) (mr : m ≤ r) (h : x ∈ simplex {l,m}) : x ∈ block l r :=
  enlarge h (by intro i hi; simp only [mem_insert,mem_singleton] at hi; rw [mem_Icc]; omega)

omit [MetricSpace Y] in
theorem merge_canvas (lm : l < m) (mr : m < r)
    (u : Writes q n l m F g) (v : Writes q n m r G g) :
    ∃ D : Node → Y, Set.EqOn D F (block l m) ∧ Set.EqOn D G (block m r) ∧
      ∀ x ∈ simplex {l,m,r}, D x = g (position q n x) := by
  let D := fun x => if x ∈ block l m then F x else
    if x ∈ block m r then G x else g (position q n x)
  have left : Set.EqOn D F (block l m) := fun _ h => if_pos h
  refine ⟨D,left,?_,?_⟩
  · intro x hx
    by_cases h : x ∈ block l m
    · rw [left h,u x,v x]
      · refine supported (I:=Icc m r) hx ?_
        intro i hi nz
        have z := mem_Icc.mp hi
        have y := mem_Icc.mp (show i ∈ Icc l m from by
          by_contra e; exact nz (h.2.2 i e))
        simp only [mem_insert,mem_singleton]; omega
      refine supported (I:=Icc l m) h ?_
      intro i hi nz
      have z := mem_Icc.mp hi
      have y := mem_Icc.mp (show i ∈ Icc m r from by
        by_contra e; exact nz (hx.2.2 i e))
      simp only [mem_insert,mem_singleton]; omega
    simp [D,h,hx]
  intro x hx
  by_cases lft : x ∈ block l m
  · rw [left lft]
    apply u
    refine supported hx ?_
    intro i hi nz
    have z := mem_Icc.mp (show i ∈ Icc l m from by
      by_contra e; exact nz (lft.2.2 _ e))
    simp only [mem_insert,mem_singleton] at hi ⊢
    omega
  by_cases rgt : x ∈ block m r
  · simp only [D,if_neg lft,if_pos rgt]
    apply v
    refine supported hx ?_
    intro i hi nz
    have z := mem_Icc.mp (show i ∈ Icc m r from by
      by_contra e; exact nz (rgt.2.2 _ e))
    simp only [mem_insert,mem_singleton] at hi ⊢
    omega
  simp [D,lft,rgt]

theorem Canvas.move (h : Canvas ι q n k Q K l r F f) (s : Splits l r K)
    (e : Set.EqOn G F (block l r)) :
    Canvas ι q n k Q K l r G f := by
  have lr : l < r := by cases s <;> omega
  refine ⟨fun x hx => (e (block_sub lr.le le_rfl hx)).trans (h.base x hx),?_,?_⟩
  · intro I m x hx y hy
    have sub : I ⊆ Icc l r := fun _ hi => mem_Icc.mpr (s.indices m hi)
    rw [e (enlarge hx sub),e (enlarge hy sub)]
    exact h.cells I m x hx y hy
  intro i li ir
  obtain ⟨g,ok,z⟩ := h.sides i li ir
  have sub : ({i,i+1} : Finset ℕ) ⊆ Icc l r := by
    intro j hj; simp only [mem_insert,mem_singleton] at hj; rw [mem_Icc]; omega
  exact ⟨g,ok,fun x hx => (e (enlarge hx sub)).trans (z x hx)⟩

omit [MetricSpace Y] in
theorem writes_change (ne : i ≠ j) (hi : i ≤ n) (hj : j ≤ n) (h : Writes q n i j F f)
    (e : Set.EqOn f g (seg (q i) (q j))) : Writes q n i j F g := by
  intro x hx
  rw [h x hx]
  apply e
  rw [← edge_image hi hj ne]
  exact ⟨x,hx,rfl⟩

theorem build_canvas (h : Code ι l r K A) (rn : r ≤ n)
    (v : Fits p k Q A (ι l) (ι r) f) :
    ∃ F, Canvas ι (p ∘ ι) n k Q K l r F f := by
  induction h generalizing f with
  | side i =>
    obtain ⟨_,g,m,e⟩ := (show Accept _ _ _ _ _ _ from v)
    let F := f ∘ position (p ∘ ι) n
    have w : Writes (p ∘ ι) n i (i+1) F f := fun _ _ => rfl
    refine ⟨F,w,fun _ h => by simp at h,?_⟩
    intro j a b
    have eq : j = i := by omega
    subst j
    exact ⟨g,m,writes_change (by omega) (by omega) rn w e⟩
  | @cut l m r K H A B lm mr left right ih jh =>
    rw [Fits] at v
    obtain ⟨g,s,e,u,v⟩ := v
    obtain ⟨F,hf⟩ := ih (by omega) u
    obtain ⟨G,hg⟩ := jh rn v
    obtain ⟨D,L,R,root⟩ := merge_canvas lm mr hf.base hg.base
    have a := hf.move left.split L
    have b := hg.move right.split R
    have w : Writes (p ∘ ι) n l r D g := by
      intro x hx
      exact root x (enlarge hx (by
        intro i hi; simp only [mem_insert,mem_singleton] at hi ⊢; omega))
    refine ⟨D,writes_change (by omega) (by omega) rn w e.symm,?_,?_⟩
    · intro I hI x hx y hy
      rcases mem_insert.mp hI with rfl|u
      · rw [root x hx,root y hy]
        have im := triangle_image lm mr rn (p ∘ ι)
        exact s _ (im ▸ Set.mem_image_of_mem _ hx) _ (im ▸ Set.mem_image_of_mem _ hy)
      rcases mem_union.mp u with i|i
      · exact a.cells _ i _ hx _ hy
      exact b.cells _ i _ hx _ hy
    intro i li ir
    rcases lt_or_ge i m with e|e
    · exact a.sides i li e
    exact b.sides i e ir

end UltrametricPotentials.Moments.Reduce
