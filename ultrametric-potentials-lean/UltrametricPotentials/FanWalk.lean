import FanVariation

/-!
# The intrinsic distance of an abstract fan

A point is represented by its barycentric weights on the full list of
vertices. Each step is in one closed face. Adjacent faces therefore
share precisely the intended edge coordinates, independently of their
developed positions. Costs are ordinary Euclidean lengths.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Perturb
open Intrinsic Finset Set

theorem triangle_length (a b c : Plane) : length a c ≤ length a b + length b c := by
  have h : (length a b * length b c)^2 =
      dot (rel b a) (rel b c) ^ 2 + det (rel b a) (rel b c) ^ 2 := by
    rw [mul_pow,length_sq,length_sq,add_comm,det_sq]
    have eq₁ : Intrinsic.sq (rel b a) = distSq a b := by simp only [Intrinsic.sq,distSq,dot,rel]; ring
    have eq₂ : Intrinsic.sq (rel b c) = distSq b c := by simp only [Intrinsic.sq,distSq,dot,rel]; ring
    rw [eq₁,eq₂]
  have pos : 0 ≤ length a b * length b c := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have le : -dot (rel b a) (rel b c) ≤ length a b * length b c := by
    apply (neg_le_abs _).trans
    apply (sq_le_sq₀ (abs_nonneg _) pos).mp
    rw [h,sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have id : distSq a c = distSq a b + distSq b c - 2*dot (rel b a) (rel b c) := by
    simp only [distSq,dot,rel]; ring
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  change length a c ^ 2 ≤ (length a b + length b c)^2
  rw [length_sq,add_sq,length_sq,length_sq,id]
  linarith only [le]

theorem segment_length (a b : Plane) {s t : ℝ} (le : s ≤ t) :
    length (point a b s) (point a b t) = (t-s)*length a b := by
  have h : distSq (point a b s) (point a b t) = (t-s)^2*distSq a b := by
    simp only [distSq,point,lin]; ring
  unfold length
  rw [h,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sub_nonneg.mpr le)]

abbrev Node := ℕ → ℝ
def corner (i : ℕ) : Node := fun j => if j = i then 1 else 0
def radial (i : ℕ) (s : ℝ) : Node := fun j => (1-s)*corner 0 j + s*corner i j

def InFace (k : ℕ) (x : Node) : Prop :=
  (∀ j, 0 ≤ x j) ∧ x 0+x k+x (k+1) = 1 ∧
    ∀ j, j ≠ 0 → j ≠ k → j ≠ k+1 → x j = 0

def position (p : ℕ → Plane) (n : ℕ) (x : Node) : Plane :=
  (∑ i ∈ vertices n, x i * (p i).1, ∑ i ∈ vertices n, x i * (p i).2)

inductive Walk (p : ℕ → Plane) (n : ℕ) (a : Node) : Node → ℝ → Prop
  | start : Walk p n a a 0
  | step {x y : Node} {s : ℝ} {k : ℕ} : Walk p n a x s →
      0 < k → k < n → InFace k x → InFace k y →
      Walk p n a y (s + length (position p n x) (position p n y))

def fanDist (p : ℕ → Plane) (n i j : ℕ) : ℝ :=
  sInf {r | Walk p n (corner i) (corner j) r}

variable {p : ℕ → Plane} {n i j k : ℕ} {s : ℝ} {x y : Node}

theorem Walk.lower (w : Walk p n x y s) : length (position p n x) (position p n y) ≤ s := by
  induction w with
  | start => simp [length,distSq]
  | @step a b _ _ _ _ _ _ _ ih =>
    exact (triangle_length (position p n x) (position p n a) (position p n b)).trans (add_le_add ih le_rfl)

theorem Walk.append {z : Node} {t : ℝ} (w : Walk p n x y s) (v : Walk p n y z t) :
    Walk p n x z (s+t) := by
  induction v with
  | start => rw [add_zero]; exact w
  | step _ a b u v ih => rw [← add_assoc]; exact ih.step a b u v

theorem face_step (p : ℕ → Plane) (a : 0 < k) (b : k < n) (u : InFace k x) (v : InFace k y) :
    Walk p n x y (length (position p n x) (position p n y)) := by
  simpa only [zero_add] using (Walk.start (p := p) (a := x)).step a b u v

theorem Walk.reverse (w : Walk p n x y s) : Walk p n y x s := by
  induction w with
  | start => exact .start
  | step _ a b u v ih =>
    rw [add_comm,length_symmetric]
    exact (face_step p a b v u).append ih

theorem position_corner (p : ℕ → Plane) (hi : i ≤ n) : position p n (corner i) = p i := by
  simp [position,corner,ite_mul,mem_vertices.mpr hi]

theorem position_radial (p : ℕ → Plane) (hi : i ≤ n) (s : ℝ) :
    position p n (radial i s) = point (p 0) (p i) s := by
  simp only [position,radial,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  simp [corner,ite_mul,mem_vertices.mpr hi,mem_vertices.mpr (Nat.zero_le n),point,lin]

theorem radial_one (i : ℕ) : radial i 1 = corner i := by
  funext j; simp [radial]

theorem radial_face (hk : 0 < k) (eq : i = k ∨ i = k+1) (hs : s ∈ Icc (0:ℝ) 1) :
    InFace k (radial i s) := by
  refine ⟨?_,?_,?_⟩
  · intro j
    have nn (a : ℕ) : 0 ≤ corner a j := by unfold corner; split <;> simp
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (nn _)) (mul_nonneg hs.1 (nn _))
  · rcases eq with rfl|rfl <;> simp [radial,corner,hk.ne',hk.ne]
  · intro j a b c
    have ne : j ≠ i := by omega
    simp [radial,corner,a,ne]

theorem corner_face (hk : 0 < k) (eq : i = 0 ∨ i = k ∨ i = k+1) :
    InFace k (corner i) := by
  rcases eq with rfl|e
  · have z : radial k 0 = corner 0 := by funext j; simp [radial]
    rw [← z]
    exact radial_face hk (Or.inl rfl) ⟨le_rfl,zero_le_one⟩
  rw [← radial_one i]
  exact radial_face hk e ⟨zero_le_one,le_rfl⟩

theorem realized (hi : i ≤ n) (hj : j ≤ n) (w : Walk p n (corner i) (corner j) (lengths p i j)) :
    fanDist p n i j = lengths p i j := by
  apply IsLeast.csInf_eq
  refine ⟨w,?_⟩
  intro r hr
  have le := Walk.lower (show Walk p n (corner i) (corner j) r from hr)
  rw [position_corner p hi,position_corner p hj] at le
  exact le

end UltrametricPotentials.Moments.Perturb
