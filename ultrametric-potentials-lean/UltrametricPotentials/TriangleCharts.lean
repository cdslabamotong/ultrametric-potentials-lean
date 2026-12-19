import BarycentricMotion
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Vary
open Intrinsic Perturb Filter Topology Finset
open scoped Classical
variable {X : Type*} [MetricSpace X] {n i j : ℕ}
  {D E U : X → Plane} {C : Finset X} {F : Finset (Set X)} {v : ℕ → X}
  {T : Triangulation (D ∘ v) n} {a b c : X} {s r : ℝ}

variable {k : ℕ} {p : Config} {W : Set X}

def mix3 (a b c : Plane) (s t : ℝ) : Plane :=
  ((1-s-t)*a.1+s*b.1+t*c.1,(1-s-t)*a.2+s*b.2+t*c.2)

def node3 (i j k : ℕ) (s t : ℝ) : Node :=
  fun l => (1-s-t)*corner i l + s*corner j l + t*corner k l

def chart (p : Config) (i j k : ℕ) (x : Plane) : Node :=
  node3 i j k (area (p i) x (p k)/area (p i) (p j) (p k))
    (area (p i) (p j) x/area (p i) (p j) (p k))

theorem chart_eval (pos : 0 < area (p i) (p j) (p k)) (s t : ℝ) :
    chart p i j k (mix3 (p i) (p j) (p k) s t) = node3 i j k s t := by
  unfold chart
  apply congrArg₂ (node3 i j k) <;> apply (div_eq_iff pos.ne').mpr <;> simp only [area,Tight.orient,mix3] <;> ring

theorem chart_affine (p : Config) (i j k : ℕ) (a b : Plane) (t : ℝ) (l : ℕ) :
    chart p i j k (point a b t) l = (1-t)*chart p i j k a l + t*chart p i j k b l := by
  have h : area (p i) (point a b t) (p k) =
      (1-t)*area (p i) a (p k)+t*area (p i) b (p k) := by
    simp only [area,Tight.orient,point,lin]; ring
  simp only [chart,node3,h,along]
  ring

theorem node_sum (hi : i ≤ n) (hj : j ≤ n) (hk : k ≤ n) (s t : ℝ) :
    ∑ l ∈ vertices n, node3 i j k s t l = 1 := by
  have f (i : ℕ) (h : i ≤ n) : ∑ l ∈ vertices n, corner i l = 1 := by
    simp [corner,mem_vertices.mpr h]
  simp only [node3,sum_add_distrib,← mul_sum,f i hi,f j hj,f k hk]
  ring

theorem node_pos (i j k l : ℕ) (hs : 0 ≤ s) (ht : 0 ≤ r) (h : s+r ≤ 1) :
    0 ≤ node3 i j k s r l := by
  have a (i : ℕ) : 0 ≤ corner i l := by unfold corner; split <;> simp
  exact add_nonneg (add_nonneg (mul_nonneg (by linarith) (a i)) (mul_nonneg hs (a j)))
    (mul_nonneg ht (a k))

theorem node_place (p : Config) (hi : i ≤ n) (hj : j ≤ n) (hk : k ≤ n) (s t : ℝ) :
    position p n (node3 i j k s t) = mix3 (p i) (p j) (p k) s t := by
  have h (f : ℕ → ℝ) (i : ℕ) (hi : i ≤ n) : ∑ l ∈ vertices n, corner i l * f l = f i := by
    simp [corner,ite_mul,mem_vertices.mpr hi]
  have step (f : ℕ → ℝ) : ∑ l ∈ vertices n, node3 i j k s t l * f l =
      (1-s-t)*f i + s*f j + t*f k := by
    simp only [node3,add_mul,mul_assoc,sum_add_distrib,← mul_sum,h f i hi,h f j hj,h f k hk]
  exact Prod.ext (step (fun l => (p l).1)) (step (fun l => (p l).2))

/-- Each closed cell is a positive triangle, with precisely its three
corner indices marked. Its convexity comes from the underlying disk. -/
structure Triangle (D : X → Plane) (v : ℕ → X) (n : ℕ) (W : Set X) (i j k : ℕ) : Prop where
  bounds : i ≤ n ∧ j ≤ n ∧ k ≤ n
  marks : ∀ l ≤ n, v l ∈ W ↔ l = i ∨ l = j ∨ l = k
  positive : 0 < area (D (v i)) (D (v j)) (D (v k))
  covers : ∀ x ∈ W, ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s+t ≤ 1 ∧
    D x = mix3 (D (v i)) (D (v j)) (D (v k)) s t

def Triangular (D : X → Plane) (v : ℕ → X) (n : ℕ) (F : Finset (Set X)) :=
  ∀ W ∈ F, ∃ i j k, Triangle D v n W i j k

omit [MetricSpace X] in
theorem Triangle.vertex (h : Triangle D v n W i j k) (l : ℕ) (hl : l ≤ n) (hw : v l ∈ W) :
    chart (D ∘ v) i j k (D (v l)) = corner l := by
  have pos : 0 < area ((D ∘ v) i) ((D ∘ v) j) ((D ∘ v) k) := h.positive
  rcases (h.marks l hl).mp hw with rfl|rfl|rfl
  · funext z; simpa [mix3,node3] using congrFun (chart_eval pos 0 0) z
  · funext z; simpa [mix3,node3] using congrFun (chart_eval pos 1 0) z
  · funext z; simpa [mix3,node3] using congrFun (chart_eval pos 0 1) z

omit [MetricSpace X] in
theorem Triangle.evaluate (h : Triangle D v n W i j k) {x : X} (hx : x ∈ W) :
    (∀ l, 0 ≤ chart (D ∘ v) i j k (D x) l) ∧
    (∑ l ∈ vertices n, chart (D ∘ v) i j k (D x) l) = 1 ∧
    position (D ∘ v) n (chart (D ∘ v) i j k (D x)) = D x := by
  obtain ⟨s,t,hs,ht,st,eq⟩ := h.covers x hx
  obtain ⟨hi,hj,hk⟩ := h.bounds
  have e := chart_eval (p:=D ∘ v) (i:=i) (j:=j) (k:=k) h.positive s t
  simp only [Function.comp_apply] at e
  rw [eq,e]
  exact ⟨fun l => node_pos i j k l hs ht st,node_sum hi hj hk _ _,node_place _ hi hj hk _ _⟩

end UltrametricPotentials.Moments.Vary
