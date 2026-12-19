import DegenerateReduction
/-! The positive premise and the conclusion are both statements on metric
quotients, with the same target, trace convention and numerical constant. -/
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

variable {T : Pattern n} {v : α → Y} {u : α → α → ℝ}

def MetricCases (N : ℕ) (p : α → Plane) (v : α → Y) (u : α → α → ℝ)
    (k : ℝ) (J : Interpolation Y) :=
  ∀ m ≤ N, ∀ (U : Pattern m) (ι : ℕ → α), StrictFaces U.faces (p ∘ ι) →
    (∀ i ≤ m, ∀ j ≤ m, u (ι i) (ι j) ≤ cornerDist U.faces m (p ∘ ι) i j) →
    Solution U (p ∘ ι) (fun i => v (ι i.val)) (fun i j => u (ι i.val) (ι j.val)) k J

theorem rim_distance (T : Pattern n) (q : Config) (h : RimSide n i j) :
    cornerDist T.faces n q i j = length (q i) (q j) := by
  rcases h with ⟨rfl,hi⟩|⟨li,lj⟩
  · exact side_distance T q (Nat.lt_succ_self i) hi (.inl rfl)
  subst i; subst j
  rw [show cornerDist T.faces n q n 0 = cornerDist T.faces n q 0 n from travel_symm _ _ _ _,
    side_distance T q T.boundary.size le_rfl (.inr ⟨rfl,rfl⟩),length_symmetric]

theorem metric_to_chart (J : Interpolation Y)
    (sol : Solution T (p ∘ ι) (fun i => v (ι i.val)) (fun i j => u (ι i.val) (ι j.val)) k J) :
    ∃ F, ChartMap ι (p ∘ ι) n k (TightRule p v u J.test) T.faces F := by
  obtain ⟨g,lip,corners,rim⟩ := sol
  let F := g ∘ projection T.boundary (p ∘ ι)
  have localMap : Local (p ∘ ι) n k T.faces F := by
    intro I m x hx y hy
    unfold F
    rw [Function.comp_apply,Function.comp_apply,projected _ _ ⟨I,m,hx⟩,projected _ _ ⟨I,m,hy⟩]
    apply (lip _ _).trans
    rw [T.boundary.face_distance _ m _ _ hx hy]
  have mark (i : ℕ) (hi : i ≤ n) : F (corner i) = v (ι i) := by
    simpa only [F,Function.comp_apply,index,min_eq_left hi] using corners _ hi
  have side (i j : ℕ) (s : RimSide n i j) (hi : i ≤ n) (hj : j ≤ n) (ne : i ≠ j)
      (I) (m : I ∈ T.faces) (a : i ∈ I) (b : j ∈ I) :
      Trace ι (p ∘ ι) n (TightRule p v u J.test) F i j := by
    obtain ⟨f,e,w⟩ := trace_ends localMap m a b ne hi hj (mark _ hi) (mark _ hj)
    refine ⟨f,⟨e,?_⟩,w⟩
    intro _ eq t ht
    have test := rim i j s
    simp only [index,min_eq_left hi,min_eq_left hj] at test
    have h := test ((rim_distance T _ s).trans eq) t ht
    have z := w _ (edge_point ne ht)
    rw [on_edge hi hj] at z
    exact z.symm.trans h
  refine ⟨F,localMap,?_,?_⟩
  · intro i hi
    obtain ⟨I,m,a,b⟩ := T.boundary.successive i hi
    exact side i _ (.inl ⟨rfl,hi⟩) (by omega) hi (by omega) _ m a b
  obtain ⟨I,m,a,b⟩ := T.split.base T.size
  exact side n 0 (.inr ⟨rfl,rfl⟩) le_rfl (Nat.zero_le _) T.boundary.size.ne' _ m b a

/-- Main implication of the collapsed-face argument in Draft 4, Section 5.1. -/
theorem section_5_1_disk {v : Fin (n+1) → Y} {u : Fin (n+1) → Fin (n+1) → ℝ}
    (J : Interpolation Y) (ok : Oriented T.faces q) (hk : 0 ≤ k)
    (lower : ∀ a b, u a b ≤ cornerDist T.faces n q a.val b.val)
    (symm : ∀ a b, u a b = u b a)
    (ultra : ∀ a b c, u a b ≤ max (u a c) (u c b))
    (span : ∀ a b, dist (v a) (v b) ≤ k * u a b)
    (positive : MetricCases n (place q) v u k J) :
    Solution T q v u k J :=
  degenerate_reduction J ok hk lower symm ultra span (fun m le U ι good h =>
    metric_to_chart J (positive m le U ι good h))

end UltrametricPotentials.Moments.Reduce
