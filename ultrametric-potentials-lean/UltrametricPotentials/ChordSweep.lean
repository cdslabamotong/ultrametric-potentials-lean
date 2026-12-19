import IntrinsicSource
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Sweeping a chord

Slide one endpoint from x to a, leaving b fixed. Straight chords form a
closed set of parameters. Chords containing a prescribed corner other
than b form a second closed set, allowing the corner to be the moving
endpoint for purposes of closedness. The interval is connected. Where
the two sets meet, the ray hypotheses make the corner strictly internal.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Intrinsic
open Set

variable {X : Type*} [MetricSpace X] {A C : Finset X} {x a b c : X} {v : X → Plane}

theorem CAT.continuous_seg (G : CAT X) (x a : X) :
    ContinuousOn (G.seg x a) (Icc (0:ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  intro s hs ε hε
  have pos : 0 < dist x a + 1 := add_pos_of_nonneg_of_pos dist_nonneg zero_lt_one
  refine ⟨ε/(dist x a + 1),div_pos hε pos,?_⟩
  intro t ht h
  rw [G.speed _ _ _ _ ht hs,← Real.dist_eq]
  linarith only [(lt_div_iff₀ pos).mp h,dist_nonneg (x:=t) (y:=s)]

theorem continuous_dist_to (G : CAT X) (x a c : X) :
    ContinuousOn (fun t => dist (G.seg x a t) c) (Icc (0:ℝ) 1) :=
  (show Continuous (fun z => dist z c) from continuous_id.dist continuous_const).comp_continuousOn
    (G.continuous_seg x a)

theorem closed_zeros {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0:ℝ) 1)) :
    IsClosed {t | t ∈ Icc (0:ℝ) 1 ∧ f t = 0} :=
  hf.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x:=(0:ℝ)))

theorem Ray.open_free (ha : Ray x A a) (hx : x ∉ A) (G : CAT X)
    {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : G.seg x a t ∉ A := by
  intro h
  have dl := G.left x a ⟨ht.1,ht.2.le⟩
  have dr := G.right x a ⟨ht.1,ht.2.le⟩
  have pos : 0 < dist x a := dist_pos.mpr (fun e => hx (e.symm ▸ ha.1))
  have ne : G.seg x a t ≠ a := dist_pos.mp (dr.symm ▸ mul_pos (sub_pos.mpr ht.2) pos)
  exact (ha.2 _ h ne).ne (by linarith only [dl,dr])

theorem sweep (G : CAT X) (d : Development v C) (sub : C ⊆ A)
    (h0 : v x = (0,0)) (hx : x ∉ A) (ha : Ray x A a) (hb : Ray x A b)
    (bad : ¬ Straight v a b) :
    ∃ t ∈ Ioo (0:ℝ) 1, Straight v (G.seg x a t) b ∧
      ∃ c ∈ C, Between (G.seg x a t) c b := by
  classical
  let P := G.seg x a
  let J := Icc (0:ℝ) 1
  let K := {t | t ∈ J ∧ Straight v (P t) b}
  let H (c : X) := {t | t ∈ J ∧ dist (P t) b = dist (P t) c + dist c b}
  let B := ⋃ c ∈ (↑(C.erase b) : Set X), H c
  have hc : IsClosed K := by
    let F := fun t => distSq (scale t (v a)) (v b) - dist (P t) b ^ 2
    have fc : ContinuousOn F J := by
      apply ContinuousOn.sub
      · simp only [distSq,scale]
        exact ContinuousOn.add
          (((continuousOn_id.mul continuousOn_const).sub continuousOn_const).pow _)
          (((continuousOn_id.mul continuousOn_const).sub continuousOn_const).pow _)
      · exact (continuous_dist_to G x a b).pow _
    have eq : K = {t | t ∈ J ∧ F t = 0} := by
      ext t
      simp only [K,mem_setOf_eq,F,P,sub_eq_zero,Straight]
      apply and_congr_right
      intro ht
      rw [(radial_segment d G h0 (ha.straight d sub) ht).1]
    rw [eq]; exact closed_zeros fc
  have hc' : IsClosed B := by
    apply (C.erase b).finite_toSet.isClosed_biUnion
    intro c _
    have cf : ContinuousOn (fun t => dist (P t) b - (dist (P t) c + dist c b)) J :=
      (continuous_dist_to G x a b).sub ((continuous_dist_to G x a c).add continuousOn_const)
    simpa only [sub_eq_zero] using closed_zeros cf
  have cover : J ⊆ K ∪ B := by
    intro t ht
    by_cases e : Straight v (P t) b
    · exact Or.inl ⟨ht,e⟩
    obtain ⟨c,hcC,_,ne,eq⟩ := d.bend _ _ e
    exact Or.inr (mem_iUnion₂.mpr ⟨c,Finset.mem_erase.mpr ⟨ne,hcC⟩,ht,eq⟩)
  have j0 : (0:ℝ) ∈ J := ⟨le_rfl,zero_le_one⟩
  have j1 : (1:ℝ) ∈ J := ⟨zero_le_one,le_rfl⟩
  have k0 : (0:ℝ) ∈ K := ⟨j0,by simpa only [P,G.start] using hb.straight d sub⟩
  have no : (1:ℝ) ∉ K := fun h => bad (by simpa only [P,G.stop] using h.2)
  obtain ⟨t,ht,kt,bt⟩ := isPreconnected_closed_iff.mp
    (show IsPreconnected J from isPreconnected_Icc) K B hc hc' cover
    ⟨0,j0,k0⟩ ⟨1,j1,(cover j1).resolve_left no⟩
  obtain ⟨c,hce,_,eq⟩ := mem_iUnion₂.mp bt
  obtain ⟨ne,hcC⟩ := Finset.mem_erase.mp hce
  have lt : t < 1 := lt_of_le_of_ne ht.2 (fun e => no (e ▸ kt))
  have pos : 0 < t := by
    apply lt_of_le_of_ne ht.1
    intro et
    rw [← et,show P 0 = x from G.start _ _] at eq
    exact (hb.2 _ (sub hcC) ne).ne eq
  exact ⟨t,⟨pos,lt⟩,kt.2,c,hcC,fun e => ha.open_free hx G ⟨ht.1,lt⟩ (e ▸ sub hcC),ne,eq⟩

end UltrametricPotentials.Intrinsic
