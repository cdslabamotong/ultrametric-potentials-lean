import NetPlane
/-! McShane's infimum formula in the manuscript's ordinary Euclidean distance. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.ScalarInfimum
open Network
variable {A : Set Plane} {g : Plane → ℝ} {C : ℝ}

theorem triangle (x y z : Plane) : euclidean x z ≤ euclidean x y + euclidean y z := by
  simpa only [Assembly.site_length] using Moments.Perturb.triangle_length x y z

theorem self (x : Plane) : euclidean x x = 0 := by
  rw [← Assembly.site_length]; simp [Moments.Perturb.length,distSq]

def shortOn (A : Set Plane) (g : Plane → ℝ) (C : ℝ) :=
  ∀ x ∈ A, ∀ y ∈ A, |g x-g y| ≤ C * euclidean x y

def costs (A : Set Plane) (g : Plane → ℝ) (C : ℝ) (x : Plane) : Set ℝ :=
  {t | ∃ z ∈ A, t = g z + C * euclidean x z}

def extend (A : Set Plane) (g : Plane → ℝ) (C : ℝ) (x : Plane) := sInf (costs A g C x)

theorem exists_cost (ne : A.Nonempty) (g : Plane → ℝ) (C : ℝ) (x : Plane) :
    (costs A g C x).Nonempty := by
  obtain ⟨w,hw⟩ := ne
  exact ⟨_,w,hw,rfl⟩

theorem lower (ne : A.Nonempty) (nn : 0 ≤ C) (h : shortOn A g C) (x : Plane) :
    BddBelow (costs A g C x) := by
  obtain ⟨w,hw⟩ := ne
  refine ⟨g w - C * euclidean w x,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have a := (le_abs_self _).trans (h w hw z hz)
  have b := mul_le_mul_of_nonneg_left (triangle w x z) nn
  linarith only [a,b]

theorem agrees (nn : 0 ≤ C) (h : shortOn A g C) {x : Plane} (hx : x ∈ A) :
    extend A g C x = g x := by
  apply le_antisymm
  · exact csInf_le (lower ⟨x,hx⟩ nn h x) ⟨x,hx,by rw [self,mul_zero,add_zero]⟩
  apply le_csInf (exists_cost ⟨x,hx⟩ g C x)
  rintro _ ⟨z,hz,rfl⟩
  linarith only [(le_abs_self _).trans (h x hx z hz)]

theorem one_side (ne : A.Nonempty) (nn : 0 ≤ C) (h : shortOn A g C) (x y : Plane) :
    extend A g C x - extend A g C y ≤ C * euclidean x y := by
  rw [sub_le_comm]
  apply le_csInf (exists_cost ne g C y)
  rintro _ ⟨z,hz,rfl⟩
  have l : extend A g C x ≤ g z + C * euclidean x z :=
    csInf_le (lower ne nn h x) ⟨z,hz,rfl⟩
  linarith only [l,mul_le_mul_of_nonneg_left (triangle x y z) nn]

theorem global_bound (ne : A.Nonempty) (nn : 0 ≤ C) (h : shortOn A g C) (x y : Plane) :
    |extend A g C x - extend A g C y| ≤ C * euclidean x y := by
  have r := one_side ne nn h y x
  rw [e_symm y x] at r
  exact abs_le.mpr ⟨by linarith only [r],one_side ne nn h x y⟩

end UltrametricPotentials.ScalarInfimum
