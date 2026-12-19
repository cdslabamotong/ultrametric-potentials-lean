import FlipBend
/-! A convex quadrilateral is the intersection of the four outer
half-planes. Only this local patch is developed injectively. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Reduce
open scoped Classical
variable {a b c d i j x y z : Plane} {s t u : ℝ} {w : Plane → ℝ}


def patch (a b c d : Plane) := tri a b c ∪ tri a d b

theorem ConvexQuad.other (h : ConvexQuad a b c d) : ConvexQuad d c a b := by
  exact ⟨⟨h.dca,h.dbc⟩,by rw [← rotate b a d]; exact h.adb,
    by rw [rotate a b c]; exact h.abc⟩

theorem ConvexQuad.meet (h : ConvexQuad a b c d) : Meet a b d c :=
  quad_meet h.adb h.abc (by rw [← rotate a d c]; exact h.dca) h.dbc

theorem in_halfplane (ha : 0 ≤ area i j a) (hb : 0 ≤ area i j b)
    (hc : 0 ≤ area i j c) (m : x ∈ tri a b c) : 0 ≤ area i j x := by
  obtain ⟨s,t,hs,ht,st,rfl⟩ := m
  have id : area i j (mix3 a b c s t) =
      (1-s-t)*area i j a + s*area i j b + t*area i j c := by
    simp only [area,Tight.orient,mix3]; ring
  rw [id]
  exact add_nonneg (add_nonneg (mul_nonneg (by linarith) ha) (mul_nonneg hs hb)) (mul_nonneg ht hc)

theorem tri_test (h : 0 < area a b c) :
    x ∈ tri a b c ↔ 0 ≤ area a b x ∧ 0 ≤ area b c x ∧ 0 ≤ area c a x := by
  constructor
  · intro m
    exact ⟨in_halfplane (by simp) (by simp) h.le m,
      in_halfplane (by rw [rotate a b c]; exact h.le) (by simp) (by simp) m,
      in_halfplane (by simp) (by rw [← rotate c a b]; exact h.le) (by simp) m⟩
  rintro ⟨l,r,o⟩
  refine ⟨area c a x / area a b c,area a b x / area a b c,div_nonneg o h.le,
    div_nonneg l h.le,?_,?_⟩
  · rw [← add_div,div_le_one h]
    have sum : area c a x + area a b x + area b c x = area a b c := by
      simp only [area,Tight.orient]; ring
    linarith
  apply Prod.ext <;> simp only [mix3] <;> field_simp <;> simp only [area,Tight.orient] <;> ring

theorem PairPos.shared (h : PairPos a b c d) :
    tri a b c ∩ tri a d b = seg a b := by
  ext x
  constructor
  · rintro ⟨l,r⟩
    have p := ((tri_test h.abc).mp l).1
    have q := ((tri_test h.adb).mp r).2.2
    rw [flip] at q
    obtain ⟨s,t,hs,_,st,rfl⟩ := l
    have eq : area a b (mix3 a b c s t) = t * area a b c := by
      simp only [area,Tight.orient,mix3]; ring
    have z : t = 0 := (mul_eq_zero.mp (eq.symm.trans (by linarith))).resolve_right h.abc.ne'
    subst t
    exact ⟨s,⟨hs,by simpa using st⟩,by simp [mix3,point,lin]⟩
  intro e
  exact ⟨edge₁ _ _ _ e,edge₃ _ _ _ (by rwa [seg_swap])⟩

theorem ConvexQuad.test (h : ConvexQuad a b c d) :
    x ∈ patch a b c d ↔
      0 ≤ area a d x ∧ 0 ≤ area d b x ∧ 0 ≤ area b c x ∧ 0 ≤ area c a x := by
  have l : 0 ≤ area a d c := by rw [← rotate a d c]; exact h.dca.le
  have r : 0 ≤ area b c d := by rw [rotate d b c]; exact h.dbc.le
  have u : 0 ≤ area c a d := by rw [rotate d c a]; exact h.dca.le
  constructor
  · rintro (m | m)
    · exact ⟨in_halfplane (by simp) h.adb.le l m,
        in_halfplane (by rw [rotate a d b]; exact h.adb.le) (by simp) h.dbc.le m,
        ((tri_test h.abc).mp m).2⟩
    exact ⟨((tri_test h.adb).mp m).1,((tri_test h.adb).mp m).2.1,
      in_halfplane (by rw [rotate a b c]; exact h.abc.le) r (by simp) m,
      in_halfplane (by simp) u (by rw [← rotate c a b]; exact h.abc.le) m⟩
  rintro ⟨e,f,g,k⟩
  rcases le_total 0 (area a b x) with m|m
  · exact .inl ((tri_test h.abc).mpr ⟨m,g,k⟩)
  exact .inr ((tri_test h.adb).mpr ⟨e,f,by rw [flip]; exact neg_nonneg.mpr m⟩)

theorem ConvexQuad.same_patch (h : ConvexQuad a b c d) : patch a b c d = patch d c a b := by
  ext x
  rw [h.test,h.other.test]
  tauto

theorem ConvexQuad.convex (h : ConvexQuad a b c d) (hx : x ∈ patch a b c d)
    (hy : y ∈ patch a b c d) : seg x y ⊆ patch a b c d := by
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨e,f,g,k⟩ := h.test.mp hx
  obtain ⟨l,m,n,o⟩ := h.test.mp hy
  rw [h.test,along,along,along,along]
  exact ⟨blend ht e l,blend ht f m,blend ht g n,blend ht k o⟩

theorem ConvexQuad.cross (h : ConvexQuad a b c d) (hx : x ∈ tri a b c)
    (hy : y ∈ tri a d b) : ∃ z ∈ seg a b, z ∈ seg x y := by
  obtain ⟨t,ht,v⟩ := balance ((tri_test h.abc).mp hx).1 ((tri_test h.adb).mp hy).2.2
  have m : point x y t ∈ seg x y := ⟨t,ht,rfl⟩
  obtain ⟨e,f,g,k⟩ := h.test.mp (h.convex (.inl hx) (.inr hy) m)
  rw [flip a b y] at v
  have eq : area a b (point x y t) = 0 := by rw [along]; linarith only [v]
  refine ⟨_,?_,m⟩
  rw [← h.toPairPos.shared]
  exact ⟨(tri_test h.abc).mpr ⟨eq.ge,g,k⟩,
    (tri_test h.adb).mpr ⟨e,f,by rw [flip,eq,neg_zero]⟩⟩

end UltrametricPotentials.Moments.Flip
