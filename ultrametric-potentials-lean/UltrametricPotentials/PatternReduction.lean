import QuotientMaps

/-! Reduction theorem on the actual presentation space of compact selection.
Use the original quotient as reference and finite corner occurrences as symbols. -/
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

variable {T : Pattern n} {v : α → Y} {u : α → α → ℝ} {P : Y → Y → ℝ → Y → Prop}

def Ref (T : Pattern n) (q : Config) (a : Fin (n+1)) : T.boundary.Space q :=
  projection T.boundary q (corner a.val)

def index (n i : ℕ) : Fin (n+1) := ⟨min i n,by omega⟩
def place (q : Config) (a : Fin (n+1)) := q a.val

theorem at_index (hi : i ≤ n) (q : Config) : place q (index n i) = q i := by
  simp [place,index,hi]

theorem at_symbol (a : Fin (n+1)) : index n a.val = a := by
  apply Fin.ext
  exact min_eq_left (Nat.le_of_lt_succ a.isLt)

theorem at_corner (hi : i ≤ n) (T : Pattern n) (q : Config) :
    Ref T q (index n i) = projection T.boundary q (corner i) := by
  simp [Ref,index,hi]

theorem trunc_position (q : Config) (n : ℕ) :
    position (place (n:=n) q ∘ index n) n = position q n := by
  funext x
  unfold position
  congr 1 <;> apply sum_congr rfl <;> intro i hi <;>
    rw [Function.comp_apply,at_index (mem_vertices.mp hi)]

theorem reference_map (T : Pattern n) (q : Config) {A : Arm (Fin (n+1))}
    (code : Code (index n) 0 n T.faces A) :
    Solves (place q) 1 (Ends (place q) (Ref T q)) (outer (index n) n A) := by
  rw [endpoint_iff code]
  refine ⟨projection T.boundary q,?_,fun i hi => (at_corner hi T q).symm⟩
  unfold Local
  rw [trunc_position]
  exact project_local T.boundary q

theorem initial_valid {A : Arm (Fin (n+1))} (code : Code (index n) 0 n T.faces A)
    (o : Oriented T.faces q) : Valid (place q) (outer (index n) n A) := by
  refine ⟨code.oriented ?_,trivial⟩
  intro i j l ij jl m
  have hl : l ≤ n := mem_vertices.mp (T.face_bound m (by simp))
  simp only [Function.comp_apply,at_index (by omega : i ≤ n),at_index (by omega : j ≤ n),at_index hl]
  exact o i j l ij jl m

theorem ref_dist (T : Pattern n) (q : Config) (a b : Fin (n+1)) :
    dist (Ref T q a) (Ref T q b) = cornerDist T.faces n q a.val b.val :=
  projected_corner _ q (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt)

omit [MetricSpace Y] in
theorem data_of_bounds {v : Fin (n+1) → Y} {u : Fin (n+1) → Fin (n+1) → ℝ}
    (lower : ∀ a b, u a b ≤ cornerDist T.faces n q a.val b.val)
    (symm : ∀ a b, u a b = u b a)
    (ultra : ∀ a b c, u a b ≤ max (u a c) (u c b))
    (zero : ∀ a b, u a b ≤ 0 → v a = v b) : Data (Ref T q) v u := by
  have d (a b) : u a b ≤ dist (Ref T q a) (Ref T q b) := by rw [ref_dist]; exact lower _ _
  exact ⟨d,symm,ultra,fun a b e => zero _ _ (by simpa only [e,dist_self] using d a b)⟩

/-- Corner distances are characterized by all short maps, with equality
attained by the original quotient map. This remains true after every route. -/
theorem route_bound {A : Arm (Fin (n+1))} {S : Disk (Fin (n+1))}
    (code : Code (index n) 0 n T.faces A) (r : Route (place q) (outer (index n) n A) S)
    {v : Fin (n+1) → Y} (h : Solves (place q) 1 (Ends (place q) v) S)
    (a b : Fin (n+1)) :
    dist (v a) (v b) ≤ cornerDist T.faces n q a.val b.val := by
  obtain ⟨F,m,g⟩ := (endpoint_iff code).mp (r.preserve.mpr h)
  unfold Local at m
  rw [trunc_position] at m
  have ha := Nat.le_of_lt_succ a.isLt
  have hb := Nat.le_of_lt_succ b.isLt
  have x := g _ ha
  have y := g _ hb
  rw [at_symbol] at x y
  have z := Local.global_bound m zero_le_one T.boundary
    (T.boundary.vertex ha) (T.boundary.vertex hb)
  rw [one_mul] at z
  rw [← x,← y]
  exact z

theorem route_sharp {A : Arm (Fin (n+1))} {S : Disk (Fin (n+1))}
    (code : Code (index n) 0 n T.faces A) (r : Route (place q) (outer (index n) n A) S) :
    Solves (place q) 1 (Ends (place q) (Ref T q)) S ∧
      ∀ a b, dist (Ref T q a) (Ref T q b) = cornerDist T.faces n q a.val b.val :=
  ⟨r.preserve.mp (reference_map T q code),ref_dist T q⟩

def Follows (p : α → Plane) (ι : ℕ → α) (_n : ℕ) (Q : Rule α Y) (F : Node → Y) (i j : ℕ) :=
  ∃ f, Q (ι i) (ι j) f ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, F (edgePoint i j t) = f (point (p (ι i)) (p (ι j)) t)

omit [MetricSpace Y] in
theorem follows_trace (h : Trace ι (p ∘ ι) n Q F i j) (hi : i ≤ n) (hj : j ≤ n) (ne : i ≠ j) :
    Follows p ι n Q F i j := by
  obtain ⟨f,m,h⟩ := h
  refine ⟨f,m,fun t ht => ?_⟩
  rw [h _ (edge_point ne ht),on_edge hi hj]
  rfl

/-- This is the induction on the number of faces for the normalized or
unnormalized walk model. The input needed after reduction consists only
of positive triangulations and the segment or point base case. -/
theorem pattern_reduction {v : Fin (n+1) → Y} {u : Fin (n+1) → Fin (n+1) → ℝ}
    (data : Data (Ref T q) v u) (ok : Oriented T.faces q) (hk : 0 ≤ k)
    (pos : ∀ S : Disk (Fin (n+1)), S.size + 1 ≤ n → Positive (place q) S →
      Solves (place q) 1 (Ends (place q) (Ref T q)) S →
      Solves (place q) k (TightRule (place q) v u P) S) :
    ∃ G : T.boundary.Space q → Y, (∀ x y, dist (G x) (G y) ≤ k * dist x y) ∧
      (∀ i ≤ n, G (projection T.boundary q (corner i)) = v (index n i)) ∧
      (∀ i < n, Follows (place q) (index n) n (TightRule (place q) v u P)
        (G ∘ projection T.boundary q) i (i+1)) ∧
      Follows (place q) (index n) n (TightRule (place q) v u P)
        (G ∘ projection T.boundary q) n 0 := by
  obtain ⟨A,code⟩ := encode (index n) T.split
  have z := section_5_1_reduction data (initial_valid code ok) (reference_map T q code)
    (P:=P) (k:=k) (fun S le => pos S (by
      have size := code.size
      simp only [outer,Disk.size,Arm.size] at le ⊢
      omega))
  obtain ⟨F,h⟩ := (outer_iff code).mp z
  have m := h.1
  unfold Local at m
  rw [trunc_position] at m
  obtain ⟨G,short,eq⟩ := Local.descend m hk T.boundary
  have rewrite (x : Node) (hx : x ∈ domain T.faces) : G (projection T.boundary q x) = F x := by
    rw [projected _ _ hx]
    exact eq ⟨x,hx⟩
  have edge (i j : ℕ) (ne : i ≠ j) (hi : i ≤ n) (hj : j ≤ n) (I : Finset ℕ) (m : I ∈ T.faces)
      (a : i ∈ I) (b : j ∈ I) (tr : Trace (index n) (place q ∘ index n) n
        (TightRule (place q) v u P) F i j) :
      Follows (place q) (index n) n (TightRule (place q) v u P) (G ∘ projection T.boundary q) i j := by
    obtain ⟨f,good,trace⟩ := follows_trace tr hi hj ne
    refine ⟨f,good,fun t ht => ?_⟩
    have sub : ({i,j} : Finset ℕ) ⊆ I := by
      intro l hl; rcases mem_insert.mp hl with rfl|e
      · exact a
      rwa [mem_singleton.mp e]
    exact (rewrite _ ⟨I,m,enlarge (edge_point ne ht) sub⟩).trans (trace t ht)
  refine ⟨G,short,fun i hi => (rewrite _ (T.boundary.corner_in hi)).trans
      (h.mark (tight_anchor _ _ _ _) hi),?_,?_⟩
  · intro i hi
    obtain ⟨I,m,a,b⟩ := T.boundary.successive i hi
    exact edge i (i+1) (by omega) (by omega) hi I m a b (h.2.1 _ hi)
  obtain ⟨I,m,a,b⟩ := T.split.base T.size
  exact edge _ _ T.boundary.size.ne' le_rfl (Nat.zero_le _) I m b a h.2.2


end UltrametricPotentials.Moments.Reduce
