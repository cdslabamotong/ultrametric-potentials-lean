import DiskExtension

/-!
# From the polygonal length metric to the seam distance formula

The only metric approximation used here is the defining property of
the intrinsic distance as the infimum of lengths of broken lines in faces.
Cutting a tree of faces along an edge separates every such line. Compactness
of the edge turns that separation into an exact distance equality.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Intrinsic
open Set

variable {X : Type*} [MetricSpace X] {F : Finset (Set X)} {C : Finset X}
  {U V L R : Set X} {v : X → Plane} {a b : X} {s : ℝ}

inductive BrokenLine (F : Finset (Set X)) (a : X) : X → ℝ → Prop
  | start : BrokenLine F a a 0
  | step {p q : X} {l : ℝ} {W : Set X} : BrokenLine F a p l →
      W ∈ F → p ∈ W → q ∈ W → BrokenLine F a q (l + dist p q)

def LengthMetric (F : Finset (Set X)) : Prop :=
  ∀ a b : X, ∀ ε : ℝ, 0 < ε → ∃ s, BrokenLine F a b s ∧ s < dist a b + ε

/-- A combinatorial cut of the whole family separating the two subtrees.
L and R may include other branches of the original tree. -/
def Separates (F : Finset (Set X)) (U V : Set X) : Prop :=
  ∃ L R : Set X, U ⊆ L ∧ V ⊆ R ∧ L ∩ R = U ∩ V ∧
    ∀ W ∈ F, W ⊆ L ∨ W ⊆ R

inductive FaceTree (v : X → Plane) (F : Finset (Set X)) : Set X → Prop
  | face {U : Set X} : U ∈ F → FaceTree v F U
  | glue {U V : Set X} : FaceTree v F U → FaceTree v F V →
      IsCompact (U ∩ V) → Cell v (U ∩ V) → Separates F U V → FaceTree v F (U ∪ V)

structure Polygon (v : X → Plane) (C : Finset X) (F : Finset (Set X)) : Prop where
  closed : ∀ U ∈ F, IsClosed U
  cell : ∀ U ∈ F, Cell v U
  sides : ∀ U ∈ F, ∀ V ∈ F, U ≠ V → ∀ z ∈ U ∩ V, z ∉ C → Opposite v U V z
  tree : FaceTree v F univ
  intrinsic : LengthMetric F

theorem BrokenLine.bound (h : BrokenLine F a b s) : dist a b ≤ s := by
  induction h with
  | start => simp
  | step _ _ _ _ ih => exact (dist_triangle _ _ _).trans (add_le_add_right ih _)

theorem BrokenLine.cross (h : BrokenLine F a b s)
    (sides : ∀ W ∈ F, W ⊆ L ∨ W ⊆ R) (ha : a ∈ L) (hb : b ∈ R) :
    ∃ p ∈ L ∩ R, dist a p + dist p b ≤ s := by
  induction h with
  | start => exact ⟨a,⟨ha,hb⟩,by simp⟩
  | @step p q l W h hw hp hq ih =>
    rcases sides W hw with left|right
    · exact ⟨q,⟨left hq,hb⟩,by rw [dist_self,add_zero]; exact (h.step hw hp hq).bound⟩
    obtain ⟨x,hx,e⟩ := ih (right hp)
    exact ⟨x,hx,by linarith only [e,dist_triangle x p q]⟩

theorem Separates.realize (split : Separates F U V) (metric : LengthMetric F)
    (compact : IsCompact (U ∩ V)) (ha : a ∈ U) (hb : b ∈ V) :
    ∃ p ∈ U ∩ V, dist a b = dist a p + dist p b := by
  obtain ⟨L,R,left,right,eq,sides⟩ := split
  have approx (ε : ℝ) (pos : 0 < ε) :
      ∃ p ∈ U ∩ V, dist a p + dist p b < dist a b + ε := by
    obtain ⟨s,h,le⟩ := metric a b ε pos
    obtain ⟨p,hp,bound⟩ := h.cross sides (left ha) (right hb)
    exact ⟨p,eq ▸ hp,bound.trans_lt le⟩
  obtain ⟨x,hx,_⟩ := approx 1 zero_lt_one
  have c : Continuous (fun p : X => dist a p + dist p b) :=
    (continuous_const.dist continuous_id).add (continuous_id.dist continuous_const)
  obtain ⟨p,hp,least⟩ := compact.exists_isMinOn ⟨x,hx⟩ c.continuousOn
  refine ⟨p,hp,le_antisymm (dist_triangle _ _ _) ?_⟩
  by_contra! bad
  obtain ⟨q,hq,lt⟩ := approx _ (sub_pos.mpr bad)
  have le : dist a p + dist p b ≤ dist a q + dist q b := least hq
  linarith only [le,lt]

theorem FaceTree.assembly (h : FaceTree v F U) (metric : LengthMetric F) : Assembly F U := by
  induction h with
  | face f => exact .face f
  | glue _ _ compact edge cut l r =>
    refine .glue l r ⟨fun _ ha _ hb => cut.realize metric compact ha hb,?_⟩
    intro a ha b hb t ht
    obtain ⟨p,hp,e,_⟩ := edge.piece a ha b hb t ht
    exact ⟨p,hp,e⟩

theorem Polygon.mesh (h : Polygon v C F) : Mesh v C F :=
  ⟨h.closed,h.cell,h.tree.assembly h.intrinsic,h.sides⟩

variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y] {A : Finset X}

/-- Lemma 4.1 with intrinsic distance specified by lengths of polygonal paths. -/
theorem polygon_extension (h : Polygon v C F) (G : CAT Y)
    (sub : C ⊆ A) (g : A → Y) (lip : ∀ i j : A, dist (g i) (g j) ≤ dist i.val j.val) :
    ∃ f : X → Y, (∀ i : A, f i.val = g i) ∧ ∀ a b, dist (f a) (f b) ≤ dist a b :=
  disk_extension h.mesh G sub g lip

end UltrametricPotentials.Intrinsic
