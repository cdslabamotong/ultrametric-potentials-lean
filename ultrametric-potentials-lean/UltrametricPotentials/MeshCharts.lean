import DevelopedMesh

/-!
# Local isometry across developed edges

A short Euclidean chord between the faces meets the common interval.
Lifting that crossing realizes its Euclidean length. Finiteness and
closedness of the cells allow a single radius at each unmarked point.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Intrinsic
open Set Filter Topology

variable {X : Type*} [MetricSpace X] {F : Finset (Set X)} {C : Finset X}
  {U V : Set X} {v : X → Plane} {z a b w : X} {t : ℝ}

theorem Mesh.lift_chord (m : Mesh v C F) (aw : Straight v a w) (bw : Straight v b w)
    (ht : t ∈ Icc (0:ℝ) 1) (e : v w = lin (1-t) t (v a) (v b)) : Straight v a b := by
  apply le_antisymm (m.short _ _)
  have left : dist a w^2 = t^2 * distSq (v a) (v b) := by
    rw [← show distSq (v a) (v w) = _ from aw,e,chord_identity]
    simp only [distSq]; ring
  have right : dist b w^2 = (1-t)^2 * distSq (v a) (v b) := by
    rw [← show distSq (v b) (v w) = _ from bw,e,chord_identity,distSq_comm (v b) (v a)]
    simp only [distSq]; ring
  have mid : dist a w * dist b w = t*(1-t)*distSq (v a) (v b) := by
    apply (sq_eq_sq₀ (mul_nonneg dist_nonneg dist_nonneg)
      (mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (distSq_nonneg _ _))).mp
    rw [mul_pow,left,right]; ring
  have le := (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg)).mpr
    (dist_triangle_right a b w)
  linarith only [le,left,right,mid]

theorem Mesh.across_edge (m : Mesh v C F) (hu : U ∈ F) (hv : V ∈ F)
    (edge : Opposite v U V z) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a ∈ U, ∀ b ∈ V, dist a z < r → dist b z < r → Straight v a b := by
  obtain ⟨n,_,left,right,δ,hδ,common⟩ := edge
  apply (show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioc (0:ℝ) δ from Ioc_mem_nhdsGT hδ).mono
  intro r hr a ha b hb da db
  obtain ⟨t,ht,cross⟩ := line_crossing (left _ ha) (right _ hb)
  have la := lt_of_le_of_lt (m.short z a) ((sq_lt_sq₀ dist_nonneg hδ.le).mpr
    (by rw [dist_comm]; exact da.trans_le hr.2))
  have lb := lt_of_le_of_lt (m.short z b) ((sq_lt_sq₀ dist_nonneg hδ.le).mpr
    (by rw [dist_comm]; exact db.trans_le hr.2))
  have close : distSq (v z) (lin (1-t) t (v a) (v b)) < δ^2 := by
    rw [chord_identity]
    have le := sub_nonneg.mpr ht.2
    have small := max_lt la lb
    linarith only [small, mul_le_mul_of_nonneg_left
      (le_max_left (distSq (v z) (v a)) (distSq (v z) (v b))) le,
      mul_le_mul_of_nonneg_left (le_max_right (distSq (v z) (v a)) (distSq (v z) (v b))) ht.1,
      mul_nonneg (mul_nonneg ht.1 le) (distSq_nonneg (v a) (v b))]
  obtain ⟨w,hw,e⟩ := common _ cross close
  exact m.lift_chord ((m.cell _ hu).1 _ ha _ hw.1) ((m.cell _ hv).1 _ hb _ hw.2) ht e

theorem Mesh.charts (m : Mesh v C F) : FlatCharts v C := by
  refine ⟨m.continuous,?_⟩
  intro z hz
  have pair : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ U ∈ F, ∀ V ∈ F,
      ∀ a ∈ U, ∀ b ∈ V, dist a z < r → dist b z < r → Straight v a b := by
    apply F.eventually_all.mpr
    intro U hu
    apply F.eventually_all.mpr
    intro V hv
    by_cases uz : z ∈ U
    · by_cases vz : z ∈ V
      · by_cases e : U = V
        · subst V
          exact Eventually.of_forall fun _ a ha b hb _ _ => (m.cell _ hu).1 a ha b hb
        exact m.across_edge hu hv (m.sides U hu V hv e z ⟨uz,vz⟩ hz)
      obtain ⟨d,hd,out⟩ := Metric.eventually_nhds_iff.mp
        ((m.closed _ hv).isOpen_compl.eventually_mem (show z ∈ Vᶜ from vz))
      exact (show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioc (0:ℝ) d from Ioc_mem_nhdsGT hd).mono
        fun _ hr _ _ _ hb _ db => (out (db.trans_le hr.2) hb).elim
    obtain ⟨d,hd,out⟩ := Metric.eventually_nhds_iff.mp
      ((m.closed _ hu).isOpen_compl.eventually_mem (show z ∈ Uᶜ from uz))
    exact (show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioc (0:ℝ) d from Ioc_mem_nhdsGT hd).mono
      fun _ hr _ ha _ _ da _ => (out (da.trans_le hr.2) ha).elim
  obtain ⟨r,hr,good⟩ := small_pos pair zero_lt_one
  refine ⟨r,hr.1,?_⟩
  intro a b da db
  obtain ⟨U,hu,ha⟩ := m.tree.cover a (mem_univ _)
  obtain ⟨V,hv,hb⟩ := m.tree.cover b (mem_univ _)
  exact good U hu V hv a ha b hb da db

end UltrametricPotentials.Intrinsic
