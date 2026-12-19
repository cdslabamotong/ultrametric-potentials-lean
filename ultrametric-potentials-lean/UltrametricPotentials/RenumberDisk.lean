import BoundaryOrderReduction

/-! A positive result in the arm language can be read in the original
numbered presentation format after moving the cut to a boundary side. -/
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

variable {S : Disk α} {T : Pattern n}

theorem sorted_eq {l m r i j o : ℕ} (lm : l < m) (mr : m < r) (ij : i < j) (jo : j < o)
    (e : ({i,j,o} : Finset ℕ) = {l,m,r}) : i = l ∧ j = m ∧ o = r := by
  have h : i ∈ ({l,m,r} : Finset ℕ) := by rw [← e]; simp
  have g : j ∈ ({l,m,r} : Finset ℕ) := by rw [← e]; simp
  have z : o ∈ ({l,m,r} : Finset ℕ) := by rw [← e]; simp
  simp only [mem_insert,mem_singleton] at h g z
  omega

theorem Code.strict (h : Code ι l r K A)
    (o : All (fun i j l => 0 < area (p i) (p j) (p l)) A (ι l) (ι r)) :
    StrictFaces K (p ∘ ι) := by
  induction h with
  | side => intro i j o _ _ m; simp at m
  | @cut l m r K H A B lm mr _ _ x y =>
    intro i j d ij jd h
    rcases mem_insert.mp h with e|v
    · obtain ⟨rfl,rfl,rfl⟩ := sorted_eq lm mr ij jd e
      exact o.1
    rcases mem_union.mp v with u|u
    · exact x o.2.1 _ _ _ ij jd u
    exact y o.2.2 _ _ _ ij jd u

theorem outer_cut (pos : Positive p ⟨a,b,A,B⟩) :
    ∃ i j C, Route p ⟨a,b,A,B⟩ ⟨i,j,C,.side⟩ ∧ Positive p ⟨i,j,C,.side⟩ := by
  induction B generalizing a b A with
  | side => exact ⟨_,_,_,.stay _,pos⟩
  | fork L c R ih _ =>
    have turn : Route p (focus a b c A L R) (focus b c a L R A) := .turn ..
    have h : Positive p ⟨c,b,.fork R a A,L⟩ := by
      exact ⟨⟨by change 0 < area (p c) (p a) (p b); rw [rotate (p b) (p c) (p a)]; exact pos.2.1,pos.2.2.2,pos.1⟩,pos.2.2.1⟩
    obtain ⟨i,j,C,u,o⟩ := ih h
    exact ⟨i,j,C,(turn.trans (.swap _)).trans u,o⟩

theorem numbered_positive (pos : Positive p S) (size : 0 < S.size) :
    ∃ (T : Pattern (S.size+1)) (ι : ℕ → α) (A : Arm α),
      Code ι 0 (S.size+1) T.faces A ∧ StrictFaces T.faces (p ∘ ι) ∧
        Route p S (outer ι (S.size+1) A) := by
  obtain ⟨a,b,C,r,g⟩ := outer_cut (a:=S.a) (b:=S.b) (A:=S.left) (B:=S.right) pos
  have u : C.size = S.size := r.size
  obtain ⟨ι,K,h,x,y⟩ := arm_numbering a b C
  rw [u] at h y
  refine ⟨⟨K,by omega,h.split⟩,ι,C,h,h.strict ?_,?_⟩
  · rw [x,y]; exact g.1
  rw [outer,x,y]
  exact r

variable {X : Type*} [MetricSpace X] {w : α → X}

theorem witness_bounds (code : Code ι 0 n T.faces A)
    (h : Solves p 1 (Ends p w) (outer ι n A)) (hi : i ≤ n) (hj : j ≤ n) :
    dist (w (ι i)) (w (ι j)) ≤ cornerDist T.faces n (p ∘ ι) i j := by
  obtain ⟨F,u,f⟩ := (endpoint_iff code).mp h
  have z := u.global_bound zero_le_one T.boundary (T.boundary.vertex hi) (T.boundary.vertex hj)
  rw [one_mul] at z
  rw [← f i hi,← f j hj]
  exact z

theorem numbered_metric {ι : ℕ → α} (code : Code ι 0 n T.faces A)
    (r : Route p (outer ι n A) S)
    (a : α → T.boundary.Space (p ∘ ι))
    (same : ∀ i ≤ n, a (ι i) = projection T.boundary (p ∘ ι) (corner i))
    (hi : i ≤ n) (hj : j ≤ n) :
    Solves p 1 (Ends p a) S ∧
    dist (a (ι i)) (a (ι j)) = cornerDist T.faces n (p ∘ ι) i j := by
  refine ⟨r.preserve.mp ((endpoint_iff code).mpr
    ⟨_,project_local _ _,fun i hi => (same i hi).symm⟩),?_⟩
  rw [same _ hi,same _ hj,projected_corner _ _ hi hj]


end UltrametricPotentials.Moments.Reduce
