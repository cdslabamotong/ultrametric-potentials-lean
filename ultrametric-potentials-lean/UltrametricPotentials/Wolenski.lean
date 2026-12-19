import WBoundary
import WLength
/-!
# Wolenski's planar comparisons

F. Wolenski, arXiv:1808.09734v1, pp. 3, 26, 31, 40. The marked
points x'_i are the assigned images of x_i. A stronger map theorem
makes order, injectivity, counts and angle conditions unnecessary.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Wolenski
open Set Intrinsic Moments.Perturb
open scoped Classical

/-- A polygonal core, a point or an interval, and finitely many
one-point gluings in the plane. A segment can already be a singleton. -/
inductive Target : Region → Prop
  | core {Y : Region} {D : Finset Plane} : Polygon Y D → Target Y
  | interval (x y : Plane) : Target (segment ℝ x y)
  | attach {Y Z : Region} : Target Y → Target Z → ∀ p : Plane, Y ∩ Z = {p} → Target (Y ∪ Z)

variable {R Y : Region} {C D : Finset Plane}

theorem Target.built (t : Target Y) : Built Y := by
  induction t with
  | core h => exact h.region.built
  | interval a b =>
    exact .base _ (edge_compact (a,b))
      ⟨a,left_mem_segment _ _ _⟩ (convex_segment a b)
  | attach _ _ p e i j =>
    exact i.join j (by rw [e]; exact singleton_nonempty _) (by rw [e]; exact convex_singleton _)

/-- Only test distinct vertex pairs joined by an unbroken straight
geodesic, without another marked vertex in its relative interior. -/
def SmoothPair (R : Region) (C : Finset Plane) (x y : Plane) : Prop :=
  x ≠ y ∧ segment ℝ x y ⊆ R ∧
  (∀ z ∈ C, z ∈ segment ℝ x y → z = x ∨ z = y) ∧
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
    pathDist R (interpolate x y s) (interpolate x y t) = (t-s)*pathDist R x y

/-- Draft 19, Corollary 4.2, now on an ordinary planar domain. -/
theorem corollary_4_2 {Z : Type*} [MetricSpace Z] [Nonempty Z] [CompactSpace Z]
    (src : Polygon R C) (G : CAT Z) (g : C → Z)
    (short : ∀ i j : C, SmoothPair R C i.val j.val →
      dist (g i) (g j) ≤ pathDist R i.val j.val) :
    ∃ f : Plane → Z, (∀ i : C, f i.val = g i) ∧
      ∀ a ∈ R, ∀ b ∈ R, dist (f a) (f b) ≤ pathDist R a b := by
  let u := fun x => if hx : x ∈ C then g ⟨x,hx⟩ else Classical.arbitrary Z
  have h := src.region.built
  have step : ∀ a ∈ C, ∀ b ∈ C, Test R C a b → dist (u a) (u b) ≤ d R a b := by
    intro a ha b hb m
    dsimp [u]; rw [dif_pos ha,dif_pos hb,← pathDist_eq h (src.inside _ ha) (src.inside _ hb)]
    by_cases n : a = b
    · subst b; rw [dist_self,chord_dist h m.1]; exact Real.sqrt_nonneg _
    exact short ⟨a,ha⟩ ⟨b,hb⟩ ⟨n,m.1,m.2,chord_speed h m.1⟩
  obtain ⟨f,hf,le⟩ := extend h src.inside src.corners G u step
  refine ⟨f,?_,?_⟩
  · intro i; rw [hf _ i.property]; simp [u,i.property]
  intro a ha b hb; rw [pathDist_eq h ha hb]; exact le a ha b hb

/-- The visible-pair test stated using the ordinary Euclidean norm. -/
theorem visible_extension {Z : Type*} [MetricSpace Z] [Nonempty Z] [CompactSpace Z]
    (src : Polygon R C) (G : CAT Z) (g : C → Z)
    (short : ∀ i j : C, segment ℝ i.val j.val ⊆ R → dist (g i) (g j) ≤ length i.val j.val) :
    ∃ f : Plane → Z, (∀ i : C, f i.val = g i) ∧
      ∀ a ∈ R, ∀ b ∈ R, dist (f a) (f b) ≤ pathDist R a b := by
  apply corollary_4_2 src G g
  intro i j pair
  rw [chord_dist src.region.built pair.2.1]; exact short i j pair.2.1

/-- One map works for every source point and every assigned vertex at once. -/
theorem comparison_map (src : Polygon R C) (dst : Target Y)
    (g : C → Plane) (inside : ∀ i, g i ∈ Y)
    (short : ∀ i j : C, SmoothPair R C i.val j.val →
      pathDist Y (g i) (g j) ≤ pathDist R i.val j.val) :
    ∃ F : Plane → Plane, MapsTo F R Y ∧ (∀ i : C, F i.val = g i) ∧
      (∀ a ∈ R, ∀ b ∈ R, pathDist Y (F a) (F b) ≤ pathDist R a b) ∧
      ∀ a ∈ R, ∀ i : C, pathDist Y (F a) (g i) ≤ pathDist R a i.val := by
  let u := fun i : C => (⟨g i,inside i⟩ : Pt dst.built)
  have step (i j : C) (m : SmoothPair R C i.val j.val) :
      dist (u i) (u j) ≤ pathDist R i.val j.val := by
    have w := short i j m
    rw [pathDist_eq dst.built (inside i) (inside j)] at w; exact w
  obtain ⟨f,hf,le⟩ := corollary_4_2 src (cat dst.built) u step
  let F := fun x => (f x).loc
  have fix (i : C) : F i.val = g i := congrArg Pt.loc (hf i)
  have lip (a) (ha : a ∈ R) (b) (hb : b ∈ R) :
      pathDist Y (F a) (F b) ≤ pathDist R a b := by
    unfold F
    rw [pathDist_eq dst.built (f a).mem (f b).mem]; exact le a ha b hb
  refine ⟨F,fun a _ => (f a).mem,fix,lip,?_⟩
  intro a ha i
  rw [← fix i]; exact lip a ha _ (src.inside _ i.property)

/-- Conjecture 1.2 (p. 3), also Statement 3.3.
The all-pairs hypothesis suffices in every boundary order. -/
theorem conjecture_1_2 (src : Polygon R C) (dst : Polygon Y D) (ι : C → D)
    (short : ∀ i j : C, pathDist Y (ι i).val (ι j).val ≤ pathDist R i.val j.val)
    (x : Fin 3 → C) (x' : Fin 3 → Plane) (assigned : ∀ i, (ι (x i)).val = x' i) :
    ∀ p ∈ R, ∃ q ∈ Y, ∀ i : Fin 3, pathDist Y q (x' i) ≤ pathDist R p (x i).val := by
  obtain ⟨F,m,_,_,all⟩ := comparison_map src (.core dst) (fun i => (ι i).val)
    (fun i => dst.inside _ (ι i).property) (fun i j _ => short i j)
  intro p hp
  refine ⟨_,m hp,?_⟩
  intro i; rw [← assigned i]; exact all p hp (x i)

/-- Conjecture 3.31 (p. 40) with the standing distance condition on p. 31.
An arbitrary index type J permits additional labels and distinct labels
at identical target locations. -/
theorem conjecture_3_31 {J : Type*} (src : Polygon R C) (dst : Target Y)
    (site : J → Plane) (inside : ∀ j, site j ∈ Y) (ι : C → J)
    (short : ∀ i j : C, SmoothPair R C i.val j.val →
      pathDist Y (site (ι i)) (site (ι j)) ≤ pathDist R i.val j.val)
    (x : Fin 3 → C) (x' : Fin 3 → Plane) (assigned : ∀ i, site (ι (x i)) = x' i) :
    ∀ p ∈ R, ∃ q ∈ Y, ∀ i : Fin 3, pathDist Y q (x' i) ≤ pathDist R p (x i).val := by
  obtain ⟨F,m,_,_,all⟩ := comparison_map src dst (site ∘ ι) (fun i => inside (ι i)) short
  intro p hp
  refine ⟨_,m hp,?_⟩
  intro i; rw [← assigned i]; exact all p hp (x i)

end UltrametricPotentials.Wolenski
