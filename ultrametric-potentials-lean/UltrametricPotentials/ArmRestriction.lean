import ArmPasting
/-! Restrict a map on the abstract disk to a compatible collection of face charts. -/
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

theorem factor_chart {P : Node → Plane} {D : Set Node} {U : Set Plane}
    (im : P '' D = U)
    (h : ∀ x ∈ D, ∀ y ∈ D, dist (F x) (F y) ≤ k * length (P x) (P y)) :
    ∃ g, Short k U g ∧ ∀ x ∈ D, F x = g (P x) := by
  have ex (a : Plane) : ∃ x, a ∈ U → x ∈ D ∧ P x = a := by
    by_cases m : a ∈ U
    · rw [← im] at m
      obtain ⟨x,v,e⟩ := m
      exact ⟨x,fun _ => ⟨v,e⟩⟩
    exact ⟨corner 0,fun e => (m e).elim⟩
  choose r l using ex
  refine ⟨F ∘ r,?_,?_⟩
  · intro a ha b hb
    have u := h _ (l a ha).1 _ (l b hb).1
    rw [(l a ha).2,(l b hb).2] at u
    exact u
  intro x hx
  obtain ⟨v,e⟩ := l (P x) (by rw [← im]; exact ⟨x,hx,rfl⟩)
  have z := h _ hx _ v
  rw [e,len_zero,mul_zero] at z
  exact dist_eq_zero.mp (le_antisymm z dist_nonneg)

omit [MetricSpace Y] in
theorem written_eq (ne : i ≠ j) (hi : i ≤ n) (hj : j ≤ n) (u : Writes q n i j F f)
    (v : Writes q n i j F g) : Set.EqOn f g (seg (q i) (q j)) := by
  rw [← edge_image hi hj ne]
  rintro _ ⟨x,hx,rfl⟩
  exact (u _ hx).symm.trans (v _ hx)

theorem restrict_canvas (h : Code ι l r K A) (rn : r ≤ n)
    (base : Short k (seg (p (ι l)) (p (ι r))) f)
    (w : Canvas ι (p ∘ ι) n k Q K l r F f) :
    Fits p k Q A (ι l) (ι r) f := by
  induction h generalizing f with
  | side i =>
    obtain ⟨g,ok,z⟩ := w.sides i le_rfl (Nat.lt_succ_self i)
    exact ⟨base,g,ok,written_eq (by omega) (by omega) rn w.base z⟩
  | @cut l m r K H A B lm mr _ _ ih jh =>
    obtain ⟨g,s,z⟩ := factor_chart (triangle_image lm mr rn (p ∘ ι))
      (w.cells _ (mem_insert_self _ _))
    have z' (i j : ℕ) (sub : ({i,j} : Finset ℕ) ⊆ {l,m,r}) : Writes (p ∘ ι) n i j F g :=
      fun _ hx => z _ (enlarge hx sub)
    rw [Fits]
    refine ⟨g,s,written_eq (by omega) (by omega) rn w.base (z' l r ?_),?_,?_⟩
    · intro i hi; simp only [mem_insert,mem_singleton] at hi ⊢; omega
    · exact ih (by omega) (s.sub (edge₁ _ _ _))
        ⟨z' _ _ (by intro i hi; simp only [mem_insert,mem_singleton] at hi ⊢; omega),
          fun _ v => w.cells _ (mem_insert_of_mem (mem_union_left _ v)),
          fun i li im => w.sides i li (im.trans mr)⟩
    exact jh rn (s.sub (edge₂ _ _ _))
      ⟨z' _ _ (by intro i hi; simp only [mem_insert,mem_singleton] at hi ⊢; omega),
        fun _ v => w.cells _ (mem_insert_of_mem (mem_union_right _ v)),
        fun i mi ir => w.sides i (lm.le.trans mi) ir⟩

def ChartMap (ι : ℕ → α) (q : Config) (n : ℕ) (k : ℝ) (Q : Rule α Y)
    (K : Faces) (F : Node → Y) :=
  Local q n k K F ∧ (∀ i < n, Trace ι q n Q F i (i+1)) ∧ Trace ι q n Q F n 0

def outer (ι : ℕ → α) (n : ℕ) (A : Arm α) : Disk α := ⟨ι 0,ι n,A,.side⟩

theorem outer_iff {T : Pattern n} (code : Code ι 0 n T.faces A) :
    Solves p k Q (outer ι n A) ↔ ∃ F, ChartMap ι (p ∘ ι) n k Q T.faces F := by
  have nn := T.boundary.size
  constructor
  · rintro ⟨f,l,r⟩
    obtain ⟨G,h⟩ := build_canvas code le_rfl l
    obtain ⟨_,g,m,e⟩ := (show Accept p k Q (ι n) (ι 0) f from r)
    have u : Writes (p ∘ ι) n n 0 G f := by rw [Writes,pair_comm]; exact h.base
    exact ⟨G,h.cells,fun i hi => h.sides i (Nat.zero_le _) hi,
      g,m,writes_change nn.ne' le_rfl (Nat.zero_le _) u e⟩
  rintro ⟨F,u,v,g,m,w⟩
  obtain ⟨I,hI,lo,hi⟩ := T.split.base T.size
  have sub : ({0,n} : Finset ℕ) ⊆ I := by
    intro i t; rcases mem_insert.mp t with rfl|e
    · exact lo
    rwa [mem_singleton.mp e]
  have z : Writes (p ∘ ι) n 0 n F g := by rw [Writes,pair_comm]; exact w
  have short : Short k (seg ((p ∘ ι) 0) ((p ∘ ι) n)) g := by
    rw [← edge_image (Nat.zero_le _) le_rfl nn.ne]
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [← z x hx,← z y hy]
    exact u _ hI _ (enlarge hx sub) _ (enlarge hy sub)
  exact ⟨g,restrict_canvas code le_rfl short ⟨z,u,fun i _ => v i⟩,
    add_side (by rw [seg_swap]; exact short) m⟩


end UltrametricPotentials.Moments.Reduce
