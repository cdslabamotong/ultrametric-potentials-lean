import FanSelection

/-!
# Comparing a positive indexed disk with the abstract presentation
Only incidence and the triangular charts enter the comparison. No equality
between intrinsic distances or hypothesis of minimality is used here.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Present
open Finset Collapse Vary Perturb Topology Filter
open scoped Classical
variable {n l i j k r : ℕ} {K L : Faces} {p q : Config} {b cap w : Moments.Table}

open Intrinsic
variable {X : Type*} [MetricSpace X] {D E : X → Plane} {C : Finset X}
  {F : Finset (Set X)} {v : ℕ → X} {R : Triangulation (D ∘ v) n}
  {W U : Set X} {x y : X} {T : Pattern n} {g : X → Node} {z : Presentation n}

/-- The physical faces have the listed cyclically ordered corners, and
every listed face occurs. -/
structure Matches (D : X → Plane) (v : ℕ → X) (F : Finset (Set X))
    (T : Pattern n) : Prop where
  onFace : ∀ W ∈ F, ∃ i j k, i < j ∧ j < k ∧ {i,j,k} ∈ T.faces ∧ Triangle D v n W i j k
  every : ∀ A ∈ T.faces, ∃ W ∈ F, ∀ i ≤ n, v i ∈ W ↔ i ∈ A

omit [MetricSpace X] in
theorem Matches.triangular (a : Matches D v F T) : Triangular D v n F := by
  intro W hw
  obtain ⟨i,j,k,_,_,_,f⟩ := a.onFace W hw
  exact ⟨i,j,k,f⟩

def Coded (D : X → Plane) (v : ℕ → X) (F : Finset (Set X))
    (T : Pattern n) (g : X → Node) : Prop :=
  ∀ W ∈ F, ∃ i j k, i < j ∧ j < k ∧ {i,j,k} ∈ T.faces ∧ Triangle D v n W i j k ∧
    ∀ x ∈ W, g x = chart (D ∘ v) i j k (D x)

theorem Matches.code (a : Matches D v F T) (M : Indexed D C F v R) :
    ∃ g, Coded D v F T g := by
  choose! I J K ij jk face tri using a.onFace
  have cover (x : X) := M.disk.mesh.tree.cover x (Set.mem_univ x)
  choose H mem inside using cover
  let g := fun x => chart (D ∘ v) (I (H x)) (J (H x)) (K (H x)) (D x)
  refine ⟨g,fun W hw => ⟨I W,J W,K W,ij W hw,jk W hw,face W hw,tri W hw,?_⟩⟩
  intro x hx
  by_cases e : H x = W
  · simp only [g,e]
  exact charts_equal M (mem x) hw e x ⟨inside x,hx⟩ (tri _ (mem x)) (tri W hw)

theorem Coded.mark (c : Coded D v F T g) (M : Indexed D C F v R) (hi : i ≤ n) :
    g (v i) = corner i := by
  obtain ⟨W,m,h⟩ := M.disk.mesh.tree.cover (v i) (Set.mem_univ _)
  obtain ⟨_,_,_,_,_,_,f,agree⟩ := c W m
  exact (agree _ h).trans (f.vertex _ hi h)

theorem Coded.placed (c : Coded D v F T g) (M : Indexed D C F v R)
    (h : Placement D v n F p E) (x : X) : E x = position p n (g x) := by
  obtain ⟨W,m,hx⟩ := M.disk.mesh.tree.cover x (Set.mem_univ _)
  obtain ⟨i,j,k,_,_,_,f,agree⟩ := c W m
  obtain ⟨s,t,hs,ht,st,e⟩ := f.covers x hx
  have r := chart_eval (p:=D ∘ v) (i:=i) (j:=j) (k:=k) f.positive s t
  simp only [Function.comp_apply] at r
  rw [agree _ hx,e,r,node_place p f.bounds.1 f.bounds.2.1 f.bounds.2.2]
  exact h.evaluate M m f hx hs ht st e

omit [MetricSpace X] in
theorem identical (D : X → Plane) (v : ℕ → X) (n : ℕ) (F : Finset (Set X)) :
    Placement D v n F (D ∘ v) D :=
  ⟨fun _ _ => rfl,fun _ _ _ _ _ _ _ _ _ _ eq => eq⟩

theorem simplex_node {u : Node} (ij : i < j) (jk : j < k)
    (h : u ∈ simplex {i,j,k}) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s+t ≤ 1 ∧ u = node3 i j k s t := by
  have sum := h.2.1
  simp [ij.ne,jk.ne,(ij.trans jk).ne] at sum
  refine ⟨u j,u k,h.1 _,h.1 _,by linarith [h.1 i],?_⟩
  funext a
  by_cases ai : a = i
  · subst a
    simp [node3,corner,ij.ne,(ij.trans jk).ne]
    linarith
  by_cases aj : a = j
  · subst a
    simp [node3,corner,ai,jk.ne]
  by_cases ak : a = k
  · subst a
    simp [node3,corner,ai,aj]
  rw [h.2.2 _ (by simp [ai,aj,ak])]
  simp [node3,corner,ai,aj,ak]

theorem node_simplex (ij : i < j) (jk : j < k) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (st : s+t ≤ 1) : node3 i j k s t ∈ simplex {i,j,k} := by
  refine ⟨fun l => node_pos _ _ _ l hs ht st,?_,?_⟩
  · simp [node3,corner,ij.ne,jk.ne,(ij.trans jk).ne,ij.ne',jk.ne',(ij.trans jk).ne']
  intro a ha
  simp only [mem_insert,mem_singleton,not_or] at ha
  simp [node3,corner,ha.1,ha.2.1,ha.2.2]

theorem chart_image (M : Indexed D C F v R) (hw : W ∈ F)
    (ij : i < j) (jk : j < k) (f : Triangle D v n W i j k)
    (agree : ∀ x ∈ W, g x = chart (D ∘ v) i j k (D x)) :
    g '' W = simplex {i,j,k} := by
  have eval := chart_eval (p:=D ∘ v) (i:=i) (j:=j) (k:=k) f.positive
  simp only [Function.comp_apply] at eval
  ext u
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨s,t,hs,ht,st,e⟩ := f.covers x hx
    rw [agree _ hx,e,eval]
    exact node_simplex ij jk hs ht st
  intro hu
  obtain ⟨s,t,hs,ht,st,rfl⟩ := simplex_node ij jk hu
  obtain ⟨hi,hj,hk⟩ := f.bounds
  obtain ⟨x,hx,e,_⟩ := (identical D v n F).realize M hw ((f.marks i hi).mpr (by simp))
    ((f.marks j hj).mpr (by simp)) ((f.marks k hk).mpr (by simp)) hs ht st
  exact ⟨x,hx,by rw [agree _ hx,e,eval]⟩

end UltrametricPotentials.Moments.Present
