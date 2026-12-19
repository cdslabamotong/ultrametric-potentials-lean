import CornerCharts

/-!
# Barycentric coordinates distinguish points of the indexed disk
The overlap argument takes place in the reference metric space. Coincidence
of developed points alone does not suffice.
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

theorem inter_cell (M : Indexed D C F v R) (hw : W ∈ F) (hu : U ∈ F) :
    Cell D (W ∩ U) := by
  let G := (M.disk.mesh.tree.piece M.disk.cell).toCAT
  have seg (A) (ha : A ∈ F) (a) (h : a ∈ A) (b) (e : b ∈ A)
      (t) (ht : t ∈ Set.Icc (0:ℝ) 1) : G.seg a b t ∈ A := by
    obtain ⟨z,hz,u,_⟩ := (M.disk.cell A ha).piece _ h _ e _ ht
    rwa [G.on_segment ht u.1 u.2]
  have dev := M.disk.mesh.charts.development G
  refine ⟨fun _ h _ e => (M.disk.cell W hw).1 _ h.1 _ e.1,?_⟩
  intro a h d e t ht
  exact ⟨G.seg a d t,⟨seg W hw a h.1 d e.1 t ht,seg U hu a h.2 d e.2 t ht⟩,
    developed_segment dev G ((M.disk.cell W hw).1 _ h.1 _ e.1) ht⟩

theorem cell_mix (h : Cell D U) {a d e : X} (ha : a ∈ U) (hd : d ∈ U) (he : e ∈ U)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (st : s+t ≤ 1) :
    ∃ x ∈ U, D x = mix3 (D a) (D d) (D e) s t := by
  by_cases z : t = 1
  · subst t
    have u : s = 0 := by linarith
    exact ⟨e,he,by simp [mix3,u]⟩
  have pos : 0 < 1-t := sub_pos.mpr (lt_of_le_of_ne (by linarith) z)
  obtain ⟨r,hr,er⟩ := h.2 a ha d hd (s/(1-t)) ⟨div_nonneg hs pos.le,
    (div_le_iff₀ pos).mpr (by linarith)⟩
  obtain ⟨x,hx,ex⟩ := h.2 r hr e he t ⟨ht,by linarith⟩
  rw [er] at ex
  exact ⟨x,hx,ex.trans (nested_mix pos.ne' _ _ _)⟩

theorem cell_injective (h : Cell D W) (hx : x ∈ W) (hy : y ∈ W) (eq : D x = D y) : x = y := by
  have e := h.1 _ hx _ hy
  simp [Straight,eq,distSq] at e
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp e.symm)

omit [MetricSpace X] in
theorem shared_position {A B : Finset ℕ} {u : Node} (a : u ∈ simplex A) (b' : u ∈ simplex B)
    (m : ∀ l ∈ A, v l ∈ W) (r : ∀ l ∈ B, v l ∈ U) (D : X → Plane) (n : ℕ) :
    ∃ f : ℕ → X, (∀ l ∈ A, f l ∈ W ∩ U) ∧
      position (D ∘ f) n u = position (D ∘ v) n u := by
  have ex : ∃ l ∈ A, l ∈ B := by
    by_contra! e
    have z := sum_eq_zero (s:=A) (f:=u) (fun l hl => b'.2.2 _ (e l hl))
    exact zero_ne_one (z.symm.trans a.2.1)
  obtain ⟨d,hd,ed⟩ := ex
  let f (l : ℕ) := if l ∈ B then v l else v d
  refine ⟨f,?_,?_⟩
  · intro l hl
    by_cases h : l ∈ B
    · simp only [f,if_pos h]; exact ⟨m l hl,r l h⟩
    simp only [f,if_neg h]; exact ⟨m d hd,r d ed⟩
  have same (c : Plane → ℝ) (l : ℕ) :
      u l * c ((D ∘ f) l) = u l * c ((D ∘ v) l) := by
    by_cases h : l ∈ B
    · simp [f,h]
    simp [b'.2.2 _ h]
  exact Prod.ext (sum_congr (rfl : vertices n = vertices n) (fun l _ => same Prod.fst l))
    (sum_congr (rfl : vertices n = vertices n) (fun l _ => same Prod.snd l))

theorem Coded.image (c : Coded D v F T g) (M : Indexed D C F v R) (hw : W ∈ F) :
    ∃ A ∈ T.faces, g '' W = simplex A ∧ ∀ i ≤ n, v i ∈ W ↔ i ∈ A := by
  obtain ⟨i,j,k,ij,jk,h,f,e⟩ := c W hw
  exact ⟨_,h,chart_image M hw ij jk f e,fun l hl => by
    simp only [f.marks l hl,mem_insert,mem_singleton]⟩

theorem Coded.injective (c : Coded D v F T g) (M : Indexed D C F v R) :
    Function.Injective g := by
  intro x y eq
  obtain ⟨W,hw,hx⟩ := M.disk.mesh.tree.cover x (Set.mem_univ _)
  obtain ⟨U,hu,hy⟩ := M.disk.mesh.tree.cover y (Set.mem_univ _)
  obtain ⟨i,j,k,ij,jk,_,f,e⟩ := c W hw
  obtain ⟨B,hb,im,marks⟩ := c.image M hu
  have ux : g x ∈ simplex {i,j,k} := by rw [← chart_image M hw ij jk f e]; exact ⟨x,hx,rfl⟩
  have uy : g x ∈ simplex B := by rw [← im,eq]; exact ⟨y,hy,rfl⟩
  obtain ⟨hi,hj,hk⟩ := f.bounds
  have mark (l : ℕ) (hl : l ∈ ({i,j,k} : Finset ℕ)) : v l ∈ W := by
    simp only [mem_insert,mem_singleton] at hl
    exact (f.marks l (by omega)).mpr hl
  obtain ⟨a,ha,same⟩ := shared_position ux uy mark
    (fun l hl => (marks l (mem_vertices.mp (T.face_bound hb hl))).mpr hl) D n
  obtain ⟨s,t,hs,ht,st,node⟩ := simplex_node ij jk ux
  obtain ⟨d,hd,ed⟩ := cell_mix (inter_cell M hw hu) (ha i (by simp)) (ha j (by simp))
    (ha k (by simp)) hs ht st
  have dx := c.placed M (identical D v n F) x
  have dy := c.placed M (identical D v n F) y
  rw [← eq] at dy
  have dd : D d = position (D ∘ v) n (g x) := by
    rw [← same,node,node_place _ hi hj hk]
    exact ed
  exact (cell_injective (M.disk.cell W hw) hx hd.1 (dx.trans dd.symm)).trans
    (cell_injective (M.disk.cell U hu) hd.2 hy (dd.trans dy.symm))

theorem Coded.cells_eq (c : Coded D v F T g) (M : Indexed D C F v R)
    (a : Matches D v F T) : F.image (fun W => g '' W) = cells T.faces := by
  ext S
  constructor
  · intro m
    obtain ⟨W,hw,rfl⟩ := mem_image.mp m
    obtain ⟨A,hA,h,_⟩ := c.image M hw
    exact mem_image.mpr ⟨A,hA,h.symm⟩
  intro m
  obtain ⟨A,hA,rfl⟩ := mem_image.mp m
  obtain ⟨W,hw,h⟩ := a.every A hA
  obtain ⟨B,hB,e,f⟩ := c.image M hw
  have eq : B = A := by
    ext l
    by_cases hl : l ≤ n
    · exact (f l hl).symm.trans (h l hl)
    exact iff_of_false (fun hb => hl (mem_vertices.mp (T.face_bound hB hb)))
      (fun ha => hl (mem_vertices.mp (T.face_bound hA ha)))
  exact mem_image.mpr ⟨W,hw,e.trans (congrArg simplex eq)⟩

end UltrametricPotentials.Moments.Present
