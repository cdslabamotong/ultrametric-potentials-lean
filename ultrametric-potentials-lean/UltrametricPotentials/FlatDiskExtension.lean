import LocalFlatness
import IntrinsicExtension

/-!
# Draft 2, Lemma 4.1 in intrinsic chart form

This version assumes only CAT(0) source comparison, a continuous planar
development and local preservation of distances off the finite corner set.
Both global development inequalities and the subdivision are derived.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Intrinsic
open Finset

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {C A : Finset X} {v : X → Plane}

theorem plane_triangle {p q r : Plane} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : distSq p q ≤ a^2) (k : distSq q r ≤ b^2) : distSq p r ≤ (a+b)^2 := by
  have e : sq (rel q p) = distSq p q := by simp only [sq,dot,rel,distSq]; ring
  have f : sq (rel q r) = distSq q r := by simp only [sq,dot,rel,distSq]; ring
  have hs := det_sq (rel q p) (rel q r)
  rw [e,f] at hs
  have u := mul_le_mul h k (distSq_nonneg q r) (sq_nonneg a)
  have l : |dot (rel q p) (rel q r)| ≤ a*b := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_pos ha hb).le).mp
    rw [sq_abs,mul_pow]
    linarith only [hs,u,sq_nonneg (det (rel q p) (rel q r))]
  rw [← dist_shift q p r,dist_formula,e,f]
  linarith only [h,k,(abs_le.mp l).1]

/-- A shortest violating pair among the endpoints and corners would split
at an intermediate corner into two shorter pairs, a contradiction. -/
theorem development_of_bends
    (h : ∀ a b, ¬ Straight v a b → ∃ c ∈ C, Between a c b) : Development v C := by
  classical
  refine ⟨?_,h⟩
  intro a b
  by_contra bad
  let S := insert a (insert b C)
  let T := (S ×ˢ S).filter (fun p => ¬ distSq (v p.1) (v p.2) ≤ dist p.1 p.2 ^ 2)
  have mem {i j : X} (hi : i ∈ S) (hj : j ∈ S) (no : ¬ distSq (v i) (v j) ≤ dist i j ^ 2) :
      (i,j) ∈ T := mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,no⟩
  have ne : T.Nonempty := ⟨(a,b),mem (by simp [S]) (by simp [S]) bad⟩
  obtain ⟨⟨p,q⟩,hpq,hm⟩ := T.exists_min_image (fun z => dist z.1 z.2) ne
  obtain ⟨e,no⟩ := mem_filter.mp hpq
  obtain ⟨hp,hq⟩ := mem_product.mp e
  obtain ⟨c,hc,u,w,eq⟩ := h p q (fun he => no (Eq.le he))
  have hs : c ∈ S := mem_insert_of_mem (mem_insert_of_mem hc)
  have la := dist_pos.mpr u.symm
  have lb := dist_pos.mpr w
  have first : distSq (v p) (v c) ≤ dist p c ^ 2 := by
    by_contra n
    have m : dist p q ≤ dist p c := hm (p,c) (mem hp hs n)
    linarith only [m,eq,lb]
  have second : distSq (v c) (v q) ≤ dist c q ^ 2 := by
    by_contra n
    have m : dist p q ≤ dist c q := hm (c,q) (mem hs hq n)
    linarith only [m,eq,la]
  apply no
  change distSq (v p) (v q) ≤ dist p q ^ 2
  rw [eq]
  exact plane_triangle la lb first second

theorem FlatCharts.development (charts : FlatCharts v C) (F : CAT X) : Development v C :=
  development_of_bends (charts.bend F)

variable [CompactSpace Y] [Nonempty Y]

/-- Intrinsic extension on a CAT(0) source locally flat off a finite set.
There is no target dimension restriction, nor any source convexity in the
developed plane. -/
theorem flat_extension (F : CAT X) (G : CAT Y) (charts : FlatCharts v C)
    (sub : C ⊆ A) (g : A → Y) (lip : ∀ i j : A, dist (g i) (g j) ≤ dist i.val j.val) :
    ∃ f : X → Y, (∀ i : A, f i.val = g i) ∧ ∀ a b, dist (f a) (f b) ≤ dist a b :=
  intrinsic_extension F G (charts.development F) sub g lip

theorem flat_extension_set (F : CAT X) (G : CAT Y) (charts : FlatCharts v C)
    (S : Set X) (sub : (↑C : Set X) ⊆ S)
    (g : S → Y) (lip : ∀ i j : S, dist (g i) (g j) ≤ dist i.val j.val) :
    ∃ f : X → Y, (∀ i : S, f i.val = g i) ∧ ∀ a b, dist (f a) (f b) ≤ dist a b :=
  extend_set F G (charts.development F) S sub g lip

end UltrametricPotentials.Intrinsic
