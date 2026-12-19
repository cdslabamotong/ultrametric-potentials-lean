import ReductionBase
/-! Section 5.1 of Draft 4. Only the positive numbered cases are required
as inputs. The conclusion is on the original zero-distance quotient. -/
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

/-- The remaining positive cases with at most N+1 corner occurrences. -/
def PositiveCases (N : ℕ) (p : α → Plane) (v : α → Y) (u : α → α → ℝ)
    (k : ℝ) (J : Interpolation Y) :=
  ∀ m ≤ N, ∀ (U : Pattern m) (ι : ℕ → α), StrictFaces U.faces (p ∘ ι) →
    (∀ i ≤ m, ∀ j ≤ m, u (ι i) (ι j) ≤ cornerDist U.faces m (p ∘ ι) i j) →
    ∃ F, ChartMap ι (p ∘ ι) m k (TightRule p v u J.test) U.faces F

theorem Interpolation.constant (J : Interpolation Y) (a : Y) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    J.path a a t = a := by
  have z := J.speed a a 0 ⟨le_rfl,zero_le_one⟩ t ht ht.1
  rw [J.start,dist_self,mul_zero,dist_comm] at z
  exact dist_eq_zero.mp (le_antisymm z dist_nonneg)

theorem trace_value (J : Interpolation Y)
    (h : Follows p ι n (TightRule p v u J.test) F i j)
    (eq : length (p (ι i)) (p (ι j)) = u (ι i) (ι j)) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    F (edgePoint i j t) = J.path (v (ι i)) (v (ι j)) t := by
  obtain ⟨f,⟨e,r⟩,b⟩ := h
  rw [b t ht]
  by_cases z : p (ι i) = p (ι j)
  · have same := e.1.symm.trans ((congrArg f z).trans e.2)
    have line : point (p (ι i)) (p (ι j)) t = p (ι i) := by
      rw [← z]; exact seg_self ⟨t,ht,rfl⟩
    rw [line,e.1,← same,J.constant _ ht]
  exact r z eq t ht

variable {X : Type*} [MetricSpace X] {w : α → X} {S : Disk α}

theorem positive_input (J : Interpolation Y) (data : Data w v u)
    (hk : 0 ≤ k) (span : ∀ a b, dist (v a) (v b) ≤ k * u a b)
    (pos : PositiveCases n p v u k J) (le : S.size + 1 ≤ n)
    (o : Positive p S) (h : Solves p 1 (Ends p w) S) :
    Solves p k (TightRule p v u J.test) S := by
  rcases Nat.eq_zero_or_pos S.size with z|large
  · exact empty_disk J data hk span z h
  obtain ⟨U,ι,A,code,strict,r⟩ := numbered_positive o large
  have g := r.preserve.mp h
  have lower (i) (hi : i ≤ S.size+1) (j) (hj : j ≤ S.size+1) :=
    (data.bound _ _).trans (witness_bounds code g hi hj)
  exact r.preserve.mpr ((outer_iff code).mpr (pos _ le U ι strict lower))

/-- Directed polygon sides in cyclic order. -/
def RimSide (n i j : ℕ) := (i+1 = j ∧ j ≤ n) ∨ (i = n ∧ j = 0)

def Solution (T : Pattern n) (q : Config) (v : Fin (n+1) → Y)
    (u : Fin (n+1) → Fin (n+1) → ℝ) (k : ℝ) (J : Interpolation Y) :=
  ∃ G : T.boundary.Space q → Y, (∀ x y, dist (G x) (G y) ≤ k * dist x y) ∧
    (∀ i ≤ n, G (projection T.boundary q (corner i)) = v (index n i)) ∧
    ∀ i j, RimSide n i j → cornerDist T.faces n q i j = u (index n i) (index n j) →
      ∀ t ∈ Set.Icc (0:ℝ) 1, G (projection T.boundary q (edgePoint i j t)) =
        J.path (v (index n i)) (v (index n j)) t

/-- Degenerate presentations reduce to the positive numbered cases, without
increasing the number of corners or altering the Lipschitz constant. -/
theorem degenerate_reduction {v : Fin (n+1) → Y} {u : Fin (n+1) → Fin (n+1) → ℝ}
    (J : Interpolation Y) (ok : Oriented T.faces q) (hk : 0 ≤ k)
    (lower : ∀ a b, u a b ≤ cornerDist T.faces n q a.val b.val)
    (symm : ∀ a b, u a b = u b a)
    (ultra : ∀ a b c, u a b ≤ max (u a c) (u c b))
    (span : ∀ a b, dist (v a) (v b) ≤ k * u a b)
    (pos : PositiveCases n (place q) v u k J) :
    Solution T q v u k J := by
  have identify (a b) (h : u a b ≤ 0) : v a = v b :=
    dist_eq_zero.mp (le_antisymm ((span a b).trans (mul_nonpos_of_nonneg_of_nonpos hk h)) dist_nonneg)
  have data := data_of_bounds lower symm ultra identify
  obtain ⟨G,lip,mark,sides,base⟩ := pattern_reduction (P:=J.test) data ok hk
    (fun _ le => positive_input J data hk span pos le)
  refine ⟨G,lip,mark,?_⟩
  intro i j h e t ht
  rcases h with ⟨rfl,hi⟩|⟨eqi,eqj⟩
  · refine trace_value J (sides i hi) ?_ ht
    rw [at_index (by omega : i ≤ n),at_index hi,← e]
    exact (side_distance T q (Nat.lt_succ_self i) hi (.inl rfl)).symm
  subst i; subst j
  refine trace_value J base ?_ ht
  rw [at_index (le_refl n),at_index (Nat.zero_le n),← e,length_symmetric]
  have rev : cornerDist T.faces n q n 0 = cornerDist T.faces n q 0 n := travel_symm _ _ _ _
  rw [rev]
  exact (side_distance T q T.boundary.size le_rfl (.inr ⟨rfl,rfl⟩)).symm


end UltrametricPotentials.Moments.Reduce
