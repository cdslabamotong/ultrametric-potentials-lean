import ReductionChecks
/-! Positive faces separate material points even when the development overlaps. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Realize
open Intrinsic Perturb Vary Collapse Present Reduce Finset
open scoped Classical
variable {n i j k l m r a b c d : ℕ} {K H : Faces} {A B I J : Finset ℕ}
    {x y : Node} {p : Config} {T : Pattern n} {t : ℝ}

def Slope (f : Plane → ℝ) := ∃ C : ℝ, 0 ≤ C ∧
  ∀ x y, dist (f x) (f y) ≤ C * length x y

variable {f g : Plane → ℝ}

theorem constant_slope (a : ℝ) : Slope (fun _ => a) :=
  ⟨0,le_rfl,fun _ _ => by simp⟩

theorem fst_slope : Slope Prod.fst := by
  refine ⟨1,zero_le_one,fun x y => ?_⟩
  rw [one_mul]
  have h := prod_le_length x y
  rw [Prod.dist_eq] at h
  exact (le_max_left _ _).trans h

theorem snd_slope : Slope Prod.snd := by
  refine ⟨1,zero_le_one,fun x y => ?_⟩
  rw [one_mul]
  have h := prod_le_length x y
  rw [Prod.dist_eq] at h
  exact (le_max_right _ _).trans h

theorem Slope.add (hf : Slope f) (hg : Slope g) : Slope (fun x => f x + g x) := by
  obtain ⟨u,hu,a⟩ := hf
  obtain ⟨v,hv,b⟩ := hg
  refine ⟨u+v,add_nonneg hu hv,fun x y => ?_⟩
  rw [add_mul]
  exact (dist_add_add_le _ _ _ _).trans (add_le_add (a x y) (b x y))

theorem Slope.scale (hf : Slope f) (a : ℝ) : Slope (fun x => f x * a) := by
  obtain ⟨u,hu,b⟩ := hf
  refine ⟨u*|a|,mul_nonneg hu (abs_nonneg _),fun x y => ?_⟩
  rw [Real.dist_eq,← sub_mul,abs_mul,mul_right_comm,← Real.dist_eq]
  exact mul_le_mul_of_nonneg_right (b x y) (abs_nonneg _)

theorem Slope.sub (hf : Slope f) (hg : Slope g) : Slope (fun x => f x - g x) := by
  simpa only [mul_neg_one,sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem chart_slope (p : Config) (i j k l : ℕ) : Slope (fun z => chart p i j k z l) := by
  have det (a b : Plane) : Slope (fun z => area a z b) := by
    simp only [area,Tight.orient]
    exact ((fst_slope.sub (constant_slope a.1)).scale (b.2-a.2)).sub
      ((snd_slope.sub (constant_slope a.2)).scale (b.1-a.1))
  have other (a b : Plane) : Slope (fun z => area a b z) := by
    simp only [flipRight a _ b]
    simpa only [mul_neg_one] using (det a b).scale (-1)
  let D := (area (p i) (p j) (p k))⁻¹
  have s := (det (p i) (p k)).scale D
  have t := (other (p i) (p j)).scale D
  simp only [chart,node3,div_eq_mul_inv]
  exact ((((constant_slope 1).sub s).sub t).scale (corner i l)).add (s.scale (corner j l))
    |>.add (t.scale (corner k l))

theorem chart_inverse (ij : i < j) (jk : j < k) (kn : k ≤ n)
    (pos : 0 < area (p i) (p j) (p k)) (h : x ∈ simplex {i,j,k}) :
    chart p i j k (position p n x) = x := by
  obtain ⟨s,t,_,_,_,rfl⟩ := simplex_node ij jk h
  rw [node_place p (by omega : i ≤ n) (by omega : j ≤ n) kn,chart_eval pos]

theorem coordinate_short (pos : StrictFaces T.faces p) (l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ Local p n C T.faces (fun x => x l) := by
  have face (A) (h : A ∈ T.faces) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ simplex A, ∀ y ∈ simplex A,
        dist (x l) (y l) ≤ C * length (position p n x) (position p n y) := by
    obtain ⟨i,j,k,_,ij,jk,kn,rfl⟩ := T.split.face h
    have pinv := fun x (hx : x ∈ simplex {i,j,k}) =>
      chart_inverse ij jk kn (pos i j k ij jk h) hx
    obtain ⟨C,pC,bound⟩ := chart_slope p i j k l
    refine ⟨C,pC,fun x hx y hy => ?_⟩
    have z := bound (position p n x) (position p n y)
    simpa only [pinv x hx,pinv y hy] using z
  choose! C nonneg bound using face
  refine ⟨∑ A ∈ T.faces, C A,sum_nonneg nonneg,fun A h x hx y hy => ?_⟩
  exact (bound A h x hx y hy).trans (mul_le_mul_of_nonneg_right
    (single_le_sum nonneg h) (Real.sqrt_nonneg _))

theorem positive_separation (pos : StrictFaces T.faces p) (x y : Point T.faces)
    (z : diskDist T.faces n p x y = 0) : x = y := by
  apply Subtype.ext
  funext l
  obtain ⟨C,c,h⟩ := coordinate_short pos l
  have e := h.global_bound c T.boundary x y
  rw [z,mul_zero] at e
  exact dist_eq_zero.mp (le_antisymm e dist_nonneg)

theorem projection_injective (pos : StrictFaces T.faces p) :
    Function.Injective (T.boundary.project p) :=
  fun x y eq => positive_separation pos x y ((T.boundary.projection_eq p x y).mp eq)

end UltrametricPotentials.Moments.Realize
