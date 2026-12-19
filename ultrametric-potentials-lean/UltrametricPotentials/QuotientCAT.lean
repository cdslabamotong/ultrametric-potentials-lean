import QuotientSeams
/-!
# CAT comparison on the entire quotient disk

The induction uses the ambient metric throughout. The cut test on
raw representatives applies even to walks leaving the current subtree.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Realize.QuotientDisk
open Intrinsic Perturb Vary Collapse Present Reduce Finset Filter Topology
open scoped Classical
variable {n l m r : ℕ} {T : Pattern n} {p : Config}
  {A I : Finset ℕ} {x y : Node} {K H : Faces}

theorem domain_sub (h : K ⊆ H) : domain K ⊆ domain H := by
  rintro _ ⟨A,m,hx⟩
  exact ⟨A,h m,hx⟩

theorem region_sub (s : Splits l r K) : domain K ⊆ simplex (Icc l r) := by
  rintro _ ⟨A,m,hx⟩
  exact enlarge hx (fun _ u => mem_Icc.mpr (s.indices m u))

theorem attach (s : Splits l r K) (link : Link T.faces l r) {U : Set Node}
    (old : Intrinsic.Piece (projection T.boundary p '' U))
    (du : U ⊆ domain T.faces) (sub : K ⊆ T.faces)
    (out : U ⊆ simplex (exterior n l r)) (side : simplex {l,r} ⊆ U)
    (child : K.Nonempty → Intrinsic.Piece (projection T.boundary p '' domain K)) :
    Intrinsic.Piece (projection T.boundary p '' (U ∪ domain K)) := by
  rcases K.eq_empty_or_nonempty with e|g
  · have z : domain K = ∅ := by ext x; simp [domain,e]
    rwa [z,Set.union_empty]
  obtain ⟨A,m⟩ := g
  obtain ⟨_,_,_,lo,ij,jk,hi,_⟩ := s.face m
  obtain ⟨B,mB,lB,rB⟩ := s.base (by omega)
  have edge : ({l,r} : Finset ℕ) ⊆ B :=
    insert_subset_iff.mpr ⟨lB,singleton_subset_iff.mpr rB⟩
  rw [Set.image_union]
  exact old.glue (child ⟨A,m⟩) (seam link du (domain_sub sub) out (region_sub s) side
    (fun _ h => ⟨B,mB,enlarge h edge⟩))

theorem fork (A : Finset ℕ) (K H : Faces) :
    domain (insert A (K ∪ H)) = (simplex A ∪ domain K) ∪ domain H := by
  ext z
  simp only [domain,Set.mem_setOf_eq,mem_insert,mem_union,Set.mem_union]
  constructor
  · rintro ⟨B,e,m⟩
    rcases e with rfl|l|r
    · exact .inl (.inl m)
    · exact .inl (.inr ⟨B,l,m⟩)
    exact .inr ⟨B,r,m⟩
  rintro ((h|⟨B,g,m⟩)|⟨B,g,m⟩)
  · exact ⟨A,.inl rfl,h⟩
  · exact ⟨B,.inr (.inl g),m⟩
  exact ⟨B,.inr (.inr g),m⟩

theorem subtree (s : Splits l r K) (sub : K ⊆ T.faces) (someFace : K.Nonempty) :
    Intrinsic.Piece (projection T.boundary p '' domain K) := by
  induction s with
  | side => simp at someFace
  | @cut l m r K H lm mr left right ih jh =>
    have top := sub (mem_insert_self _ _)
    have rn := mem_vertices.mp (T.face_bound top (show r ∈ _ by simp))
    have llink : Link T.faces l m := ⟨lm,_,top,by simp,by simp⟩
    have rlink : Link T.faces m r := ⟨mr,_,top,by simp,by simp⟩
    have ls : K ⊆ T.faces := fun _ h => sub (mem_insert_of_mem (mem_union_left _ h))
    have rs : H ⊆ T.faces := fun _ h => sub (mem_insert_of_mem (mem_union_right _ h))
    have du : simplex {l,m,r} ⊆ domain T.faces := fun _ h => ⟨_,top,h⟩
    have out (a b : ℕ) (h : a=l ∧ b=m ∨ a=m ∧ b=r) :
        simplex {l,m,r} ⊆ simplex (exterior n a b) := by
      refine fun _ x => enlarge x ?_
      intro i hi
      rw [exterior_mem]
      simp only [mem_insert,mem_singleton] at hi
      omega
    have leftTree := attach left llink (tile_piece (p := p) top (Finset.Subset.refl _))
      du ls (out l m (by omega))
      (fun _ x => enlarge x (by intro i h; simp only [mem_insert,mem_singleton] at h ⊢; omega))
      (ih ls)
    rw [fork]
    refine attach right rlink leftTree (Set.union_subset du (domain_sub ls)) rs ?_ ?_ (jh rs)
    · apply Set.union_subset (out m r (by omega))
      apply (region_sub left).trans
      refine fun _ x => enlarge x ?_
      intro i h
      rw [exterior_mem]
      rw [mem_Icc] at h
      omega
    apply Set.Subset.trans _ Set.subset_union_left
    refine fun _ x => enlarge x ?_
    intro i hi
    simp only [mem_insert,mem_singleton] at hi ⊢
    omega

theorem comparison (T : Pattern n) (p : Config) :
    Intrinsic.Piece (Set.univ : Set (T.boundary.Space p)) := by
  obtain ⟨A,m,_⟩ := T.split.base T.size
  rw [← full]
  exact subtree T.split (Finset.Subset.refl _) ⟨A,m⟩

/-- No strict orientation, distinctness or area hypothesis is needed. -/
def cat (T : Pattern n) (p : Config) : CAT (T.boundary.Space p) :=
  (comparison T p).toCAT

end UltrametricPotentials.Moments.Realize.QuotientDisk
