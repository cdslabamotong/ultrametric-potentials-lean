import PlaneTriangulation

/-! A small neighborhood of a vertex meets only incident triangles.
The product metric is used only for neighborhoods. The geometry uses
the existing real affine segments and signed areas. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Dual
open Delaunay Moments Finset
open scoped Classical

variable {n : ℕ} {p : Sites n} {b : Table n} {F : Finset (Set (Fin n))}
  {i j k l a c : Fin n} {S T : Set (Fin n)} {h : Plane → ℝ}
open Filter Topology

theorem continuous_flat (f : Flat h) : Continuous h := by
  obtain ⟨a,b,c,d⟩ := f
  rw [show h = fun X : Plane => a*X.1 + b*X.2 + c from funext d]
  exact ((continuous_const.mul continuous_fst).add
    (continuous_const.mul continuous_snd)).add continuous_const

theorem closed_cell (u : Triangulates p F) (s : S ∈ F) : IsClosed (cell p S) := by
  obtain ⟨x,y,z,_,pos,eq⟩ := u.triangle S s
  have half (A B : Plane) : IsClosed {X | 0 ≤ area A B X} :=
    isClosed_le continuous_const (continuous_flat (flat_area A B))
  have d : cell p S = {X | 0 ≤ area (p x) (p y) X} ∩
      ({X | 0 ≤ area (p y) (p z) X} ∩ {X | 0 ≤ area (p z) (p x) X}) := by
    ext X
    rw [eq]
    exact Flip.tri_test pos
  rw [d]
  exact (half _ _).inter ((half _ _).inter (half _ _))

theorem star_radius (u : Triangulates p F) (i : Fin n) :
    ∃ r : ℝ, 0 < r ∧ ∀ ⦃X⦄, X ∈ Metric.ball (p i) r →
      ∀ S ∈ F, X ∈ cell p S → i ∈ S := by
  apply Metric.eventually_nhds_iff.mp
  apply (eventually_all_finite F.finite_toSet).mpr
  intro S s
  by_cases a : i ∈ S
  · exact Eventually.of_forall (fun _ _ => a)
  have no : p i ∉ cell p S := fun m => a ((u.site ⟨_,s,Set.Subset.rfl⟩ i).mp m)
  have v : ∀ᶠ X in 𝓝 (p i), X ∈ (cell p S)ᶜ :=
    (closed_cell u s).isOpen_compl.mem_nhds no
  exact v.mono (fun _ o m => (o m).elim)

theorem convex_box (X : Plane) (r : ℝ) : Convex ℝ (Metric.ball X r) := by
  have eq : Metric.ball X r = Metric.ball X.1 r ×ˢ Metric.ball X.2 r := by
    ext Y
    simp only [Set.mem_prod,Metric.mem_ball,Prod.dist_eq,max_lt_iff]
  rw [eq,Real.ball_eq_Ioo,Real.ball_eq_Ioo]
  exact (convex_Ioo _ _).prod (convex_Ioo _ _)

theorem along_continuous (A B : Plane) : Continuous (interpolate A B) := by
  unfold interpolate
  exact (((continuous_const.sub continuous_id).mul continuous_const).add
    (continuous_id.mul continuous_const)).prodMk
    (((continuous_const.sub continuous_id).mul continuous_const).add
    (continuous_id.mul continuous_const))

theorem segment_connected (A B : Plane) : IsPreconnected (segment ℝ A B) := by
  rw [segment_eq_image]
  exact isPreconnected_Icc.image (interpolate A B) (along_continuous A B).continuousOn

theorem lower_vertex (f : Flat h) {X : Plane} (m : X ∈ cell p S)
    (d : h X < h (p i)) : ∃ j ∈ S, h (p j) < h (p i) := by
  by_contra! no
  have b : h (p i) ≤ h X ∧ (h (p i) = h X → X ∈ (Set.univ : Set Plane)) := by
    refine (flat_const _).compare f convex_univ ?_ m
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨no j hj,fun _ => Set.mem_univ _⟩
  exact not_lt_of_ge b.1 d

theorem lower_convex (f : Flat h) (z : ℝ) : Convex ℝ {X | h X < z} := by
  apply convex_iff_openSegment_subset.mpr
  intro A ha B hb X e
  obtain ⟨t,ht,rfl⟩ := EligibleGraph.mem_open_iff.mp e
  change h A < z at ha
  change h B < z at hb
  change h _ < z
  rw [f.along]
  have d := add_lt_add (mul_lt_mul_of_pos_left ha (sub_pos.mpr ht.2))
    (mul_lt_mul_of_pos_left hb ht.1)
  linarith only [d]

theorem near_lower (f : Flat h) (d : h (p j) < h (p i))
    {r : ℝ} (hr : 0 < r) :
    ∃ X ∈ segment ℝ (p i) (p j), X ∈ Metric.ball (p i) r ∧ h X < h (p i) := by
  have c := (along_continuous (p i) (p j)).continuousAt (x := (0:ℝ))
  have z : interpolate (p i) (p j) 0 = p i := by simp [interpolate]
  have near : ∀ᶠ t in 𝓝 (0:ℝ), interpolate (p i) (p j) t ∈ Metric.ball (p i) r :=
    c.preimage_mem_nhds (by rw [z]; exact Metric.ball_mem_nhds _ hr)
  have a := near.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have interval : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioo (0:ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t,m,b⟩ := (interval.and a).exists
  refine ⟨_,EligibleGraph.mem_segment_iff.mpr ⟨t,⟨m.1.le,m.2.le⟩,rfl⟩,b,?_⟩
  rw [f.along]
  linarith only [mul_lt_mul_of_pos_left d m.1]

end UltrametricPotentials.Dual
