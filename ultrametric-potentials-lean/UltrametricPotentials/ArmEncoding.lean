import CollapsedFaces

/-! Encode the triangulations of Section 5.1 by rooted arms. -/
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

inductive Code (ι : ℕ → α) : ℕ → ℕ → Faces → Arm α → Prop
  | side (i : ℕ) : Code ι i (i+1) ∅ .side
  | cut {l m r K H A B} (lm : l < m) (mr : m < r)
      (left : Code ι l m K A) (right : Code ι m r H B) :
      Code ι l r (insert {l,m,r} (K ∪ H)) (.fork A (ι m) B)

theorem encode (ι : ℕ → α) (s : Splits l r K) : ∃ A, Code ι l r K A := by
  induction s with
  | side i => exact ⟨_,.side i⟩
  | cut lm mr _ _ x y =>
    obtain ⟨A,u⟩ := x
    obtain ⟨B,v⟩ := y
    exact ⟨_,.cut lm mr u v⟩

theorem Code.split (h : Code ι l r K A) : Splits l r K := by
  induction h with
  | side i => exact .side i
  | cut lm mr _ _ x y => exact .cut lm mr x y

theorem Code.size (h : Code ι l r K A) : l + A.size + 1 = r := by
  induction h with
  | side i => rfl
  | cut _ _ _ _ x y => rw [Arm.size]; omega

theorem Code.oriented (h : Code ι l r K A) (pos : Oriented K (p ∘ ι)) :
    All (fun i j k => 0 ≤ area (p i) (p j) (p k)) A (ι l) (ι r) := by
  induction h with
  | side => trivial
  | @cut l m r K H A B lm mr _ _ x y =>
    exact ⟨pos l m r lm mr (by simp),
      x (fun i j k u v w => pos i j k u v (mem_insert_of_mem (mem_union_left _ w))),
      y (fun i j k u v w => pos i j k u v (mem_insert_of_mem (mem_union_right _ w)))⟩

theorem supported (h : x ∈ simplex I) (e : ∀ i ∈ I, x i ≠ 0 → i ∈ J) :
    x ∈ simplex J := by
  have z (i : ℕ) (hi : i ∉ J) : x i = 0 := by
    by_cases m : i ∈ I
    · exact not_ne_iff.mp (fun u => hi (e i m u))
    exact h.2.2 _ m
  refine ⟨h.1,?_,z⟩
  calc
    _ = ∑ i ∈ I ∪ J, x i := sum_subset subset_union_right (fun i _ a => z i a)
    _ = ∑ i ∈ I, x i := (sum_subset subset_union_left (fun i _ a => h.2.2 i a)).symm
    _ = 1 := h.2.1

theorem enlarge (h : x ∈ simplex I) (e : I ⊆ J) : x ∈ simplex J :=
  supported h fun _ m _ => e m

def edgePoint (i j : ℕ) (t : ℝ) : Node := fun u => (1-t)*corner i u + t*corner j u

theorem edge_point (ne : i ≠ j) (h : t ∈ Set.Icc (0:ℝ) 1) :
    edgePoint i j t ∈ simplex {i,j} := by
  have z (a u : ℕ) : 0 ≤ corner a u := by unfold corner; split <;> simp
  refine ⟨fun u => add_nonneg (mul_nonneg (sub_nonneg.mpr h.2) (z _ _))
    (mul_nonneg h.1 (z _ _)),?_,?_⟩
  · simp [edgePoint,corner,ne,ne.symm]
  intro u hu
  simp only [mem_insert,mem_singleton,not_or] at hu
  simp [edgePoint,corner,hu.1,hu.2]

theorem edge_param (ne : i ≠ j) (h : x ∈ simplex {i,j}) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, x = edgePoint i j t := by
  have s := h.2.1
  simp [ne] at s
  refine ⟨x j,⟨h.1 _,by linarith [h.1 i]⟩,?_⟩
  funext u
  by_cases a : u = i
  · subst u; simp [edgePoint,corner,ne]; linarith
  by_cases b : u = j
  · subst u; simp [edgePoint,corner,a]
  simp [edgePoint,corner,a,b,h.2.2 u (by simp [a,b])]

theorem on_edge (hi : i ≤ n) (hj : j ≤ n) (q : Config) (t : ℝ) :
    position q n (edgePoint i j t) = point (q i) (q j) t := by
  rw [place_sum q n (corner i) (corner j) (edgePoint i j t) t (fun _ => rfl),position_corner q hi,position_corner q hj]

theorem edge_image (hi : i ≤ n) (hj : j ≤ n) (ne : i ≠ j) (q : Config) :
    position q n '' simplex {i,j} = seg (q i) (q j) := by
  ext z
  constructor
  · rintro ⟨x,h,rfl⟩
    obtain ⟨t,ht,rfl⟩ := edge_param ne h
    exact ⟨_,ht,on_edge hi hj q t⟩
  rintro ⟨t,ht,rfl⟩
  exact ⟨_,edge_point ne ht,on_edge hi hj q t⟩

theorem triangle_image (lm : l < m) (mr : m < r) (rn : r ≤ n) (q : Config) :
    position q n '' simplex {l,m,r} = tri (q l) (q m) (q r) := by
  ext z
  constructor
  · rintro ⟨x,h,rfl⟩
    obtain ⟨s,t,hs,ht,st,rfl⟩ := simplex_node lm mr h
    exact ⟨s,t,hs,ht,st,node_place q (by omega) (by omega) rn _ _⟩
  rintro ⟨s,t,hs,ht,st,rfl⟩
  exact ⟨_,node_simplex lm mr hs ht st,node_place q (by omega) (by omega) rn _ _⟩


end UltrametricPotentials.Moments.Reduce
