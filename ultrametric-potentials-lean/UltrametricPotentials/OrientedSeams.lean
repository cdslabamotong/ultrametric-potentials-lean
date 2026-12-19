import SharedInterval
/-! The order test determines the signs of the two developed half-planes.
Only intersections in the material disk enter the test. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Realize
open Intrinsic Perturb Vary Collapse Present Reduce Finset
open scoped Classical
variable {n i j k l m r a b c d : ℕ} {K H : Faces} {A B I J : Finset ℕ}
    {x y : Node} {p : Config} {T : Pattern n} {t : ℝ}

theorem face_height (ij : i < j) (ki : k ≠ i) (kj : k ≠ j)
    (h : x ∈ simplex {i,j,k}) (sub : ({i,j,k} : Finset ℕ) ⊆ vertices n) (p : Config) :
    area (p i) (p j) (position p n x) = x k * area (p i) (p j) (p k) := by
  have s := h.2.1
  simp [ij.ne,ki.symm,kj.symm] at s
  have w : x i = 1 - (x j + x k) := by linarith
  have expand (f : ℕ → ℝ) : (∑ a ∈ vertices n, x a * f a) =
      x i * f i + (x j * f j + x k * f k) := by
    rw [← sum_subset sub (f:=fun a => x a * f a) (fun a _ ha => by simp only [h.2.2 a ha,zero_mul])]
    simp [ij.ne,ki.symm,kj.symm]
  simp only [area,Tight.orient,position,expand (fun a => (p a).1),expand (fun a => (p a).2),w]
  ring

theorem reverse_opposite {X : Type*} {D : X → Plane} {U V : Set X} {z : X}
    (h : Opposite D U V z) : Opposite D V U z := by
  obtain ⟨N,p,l,r,δ,pos,u⟩ := h
  have e (q : Plane) : dot (-N) q = -dot N q := by
    simp only [dot,Prod.fst_neg,Prod.snd_neg]; ring
  refine ⟨-N,?_,?_,?_,δ,pos,?_⟩
  · have g : Intrinsic.sq (-N) = Intrinsic.sq N := by
      simp only [Intrinsic.sq,dot,Prod.fst_neg,Prod.snd_neg]; ring
    rwa [g]
  · intro x hx; rw [e]; exact neg_nonpos.mpr (r x hx)
  · intro x hx; rw [e]; exact neg_nonneg.mpr (l x hx)
  intro q eq lt
  rw [e,neg_eq_zero] at eq
  rw [Set.inter_comm]
  exact u q eq lt

namespace Model
variable (M : Model n)
variable {u v z : M.Space} {U V : Set M.Space}

theorem oriented_pair (h : Link M.pattern.faces i j) (jn : j ≤ n)
    (eq : U ∩ V = M.tile {i,j}) (hz : z ∈ U ∩ V) (out : z ∉ M.marks)
    (left : ∀ u ∈ U, area (M.p i) (M.p j) (M.dev u) ≤ 0)
    (right : ∀ v ∈ V, 0 ≤ area (M.p i) (M.p j) (M.dev v)) : Opposite M.dev U V z := by
  obtain ⟨t,ht,e⟩ := M.inner_edge h.1 jn (eq ▸ hz) out
  obtain ⟨N,pos,line⟩ := normal_line (M.edge_ne h) t e
  obtain ⟨δ,p,near⟩ := open_segment (M.edge_ne h) ht e
  refine ⟨N,pos,fun u v => (line _).trans_le (left u v),
    fun u v => (right u v).trans_eq (line _).symm,δ,p,?_⟩
  intro q zero small
  have onEdge := near q ((line _).symm.trans zero) small
  rw [← M.edge_image_exact h,← eq] at onEdge
  exact onEdge

theorem sides (m : U ∈ M.faces) (g : V ∈ M.faces) (ne : U ≠ V)
    (hz : z ∈ U ∩ V) (out : z ∉ M.marks) : Opposite M.dev U V z := by
  obtain ⟨i,j,a,b,ij,jn,ai,aj,bi,bj,ab,hA,hB,rfl,rfl,eq⟩ := M.shared_indices m g ne hz out
  have h : Link M.pattern.faces i j := ⟨ij,_,hA,by simp,by simp⟩
  have order := third_sides M.pattern.split hA hB ij ai aj bi bj ab
  have first := order_area M.pos hA ij ai aj
  have second := order_area M.pos hB ij bi bj
  have eA (x) (hx : x ∈ M.tile {i,j,a}) :
      area (M.p i) (M.p j) (M.dev x) = M.raw x a * area (M.p i) (M.p j) (M.p a) :=
    face_height ij ai aj hx (M.pattern.face_bound hA) M.p
  have eB (x) (hx : x ∈ M.tile {i,j,b}) :
      area (M.p i) (M.p j) (M.dev x) = M.raw x b * area (M.p i) (M.p j) (M.p b) :=
    face_height ij bi bj hx (M.pattern.face_bound hB) M.p
  by_cases e : i < a ∧ a < j
  · refine M.oriented_pair h jn eq hz out ?_ ?_
    · intro x hx
      rw [eA x hx]
      exact mul_nonpos_of_nonneg_of_nonpos (hx.1 a) (first.1 e).le
    intro x hx
    rw [eB x hx]
    exact mul_nonneg (hx.1 b) (second.2 (order.mp e)).le
  have inB : i < b ∧ b < j := by omega
  apply reverse_opposite
  refine M.oriented_pair h jn (Set.inter_comm _ _ |>.trans eq) ⟨hz.2,hz.1⟩ out ?_ ?_
  · intro x hx
    rw [eB x hx]
    exact mul_nonpos_of_nonneg_of_nonpos (hx.1 b) (second.1 inB).le
  intro x hx
  rw [eA x hx]
  exact mul_nonneg (hx.1 a) (first.2 e).le

theorem polygon : Polygon M.dev M.marks M.faces :=
  ⟨fun _ h => M.closed h,fun _ h => M.cell h,
    fun _ l _ r e _ z out => M.sides l r e z out,M.face_tree,M.intrinsic⟩

theorem indexed : Indexed M.dev M.marks M.faces M.mark M.triangulation :=
  ⟨M.polygon,fun _ => M.mem_marks,fun _ hi _ hj => M.distinct hi hj,fun e => M.link_bound e,
    fun e _ => M.edge e,fun e _ h inside _ hn hx => M.order e h inside hn hx,
    fun _ m _ a _ b _ c => M.extreme m a b c,fun _ h _ g ne _ x => M.common h g ne x⟩

end Model

end UltrametricPotentials.Moments.Realize
