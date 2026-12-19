import CircleRebuild

/-!
# Continuity of the reconstruction and persistence of strict inequalities
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Perturb
open Filter Topology
variable {a b c : ℝ → Plane} {r s : ℝ → ℝ} {u : ℝ}

theorem cont_sq (ha : ContinuousAt a u) (hb : ContinuousAt b u) :
    ContinuousAt (fun t => distSq (a t) (b t)) u :=
  ((ha.fst.sub hb.fst).pow 2).add ((ha.snd.sub hb.snd).pow 2)

theorem cont_area (ha : ContinuousAt a u) (hb : ContinuousAt b u) (hc : ContinuousAt c u) :
    ContinuousAt (fun t => area (a t) (b t) (c t)) u :=
  ((hb.fst.sub ha.fst).mul (hc.snd.sub ha.snd)).sub
    ((hb.snd.sub ha.snd).mul (hc.fst.sub ha.fst))

theorem cont_proj (ha : ContinuousAt a u) (hb : ContinuousAt b u)
    (hr : ContinuousAt r u) (hs : ContinuousAt s u) :
    ContinuousAt (fun t => proj (a t) (b t) (r t) (s t)) u :=
  (((cont_sq ha hb).add hr).sub hs).div_const 2

theorem cont_disc (ha : ContinuousAt a u) (hb : ContinuousAt b u)
    (hr : ContinuousAt r u) (hs : ContinuousAt s u) :
    ContinuousAt (fun t => disc (a t) (b t) (r t) (s t)) u :=
  ((cont_sq ha hb).mul hr).sub ((cont_proj ha hb hr hs).pow 2)

theorem cont_signed (e : ℝ) (hr : ContinuousAt r u) :
    ContinuousAt (fun t => signedRoot e (r t)) u := by
  by_cases h : e < 0
  · simp only [signedRoot,if_pos h]
    exact hr.sqrt.neg
  simp only [signedRoot,if_neg h]
  exact hr.sqrt

theorem cont_rebuild (ha : ContinuousAt a u) (hb : ContinuousAt b u)
    (hr : ContinuousAt r u) (hs : ContinuousAt s u) (e : ℝ)
    (base : distSq (a u) (b u) ≠ 0) :
    ContinuousAt (fun t => rebuild (a t) (b t) (r t) (s t) e) u := by
  have m := cont_sq ha hb
  have x := hb.fst.sub ha.fst
  have y := hb.snd.sub ha.snd
  have j := cont_proj ha hb hr hs
  have k := cont_signed e (cont_disc ha hb hr hs)
  have left := ha.fst.add (((j.mul x).sub (k.mul y)).div m base)
  have right := ha.snd.add (((j.mul y).add (k.mul x)).div m base)
  exact left.prodMk right

theorem stays_pos (hr : ContinuousAt r u) (h : 0 < r u) : ∀ᶠ t in 𝓝 u, 0 < r t :=
  (continuousAt_const (y := (0:ℝ))).eventually_lt hr h

theorem stays_valid (ha : ContinuousAt a u) (hb : ContinuousAt b u)
    (hr : ContinuousAt r u) (hs : ContinuousAt s u) {x : Plane}
    (first : r u = distSq (a u) x) (second : s u = distSq (b u) x)
    (nz : area (a u) (b u) x ≠ 0) :
    ∀ᶠ t in 𝓝 u, 0 < distSq (a t) (b t) ∧ 0 < disc (a t) (b t) (r t) (s t) := by
  have pos : 0 < disc (a u) (b u) (r u) (s u) := by
    rw [first,second,disc_original]; exact sq_pos_of_ne_zero nz
  exact (stays_pos (cont_sq ha hb) (positive_base nz)).and (stays_pos (cont_disc ha hb hr hs) pos)

theorem eventually_bounded (n : ℕ) (P : ℕ → ℝ → Prop)
    (h : ∀ i ≤ n, ∀ᶠ t in 𝓝 u, P i t) : ∀ᶠ t in 𝓝 u, ∀ i ≤ n, P i t := by
  simp only [← mem_vertices]
  exact (Finset.eventually_all (vertices n)).mpr (fun i hi => h i (mem_vertices.mp hi))

theorem small_interval {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (0:ℝ), P t) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → P t := by
  obtain ⟨δ,pos,k⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨δ,pos,fun t ht => k (by rw [Real.dist_eq,sub_zero]; exact ht)⟩

end UltrametricPotentials.Moments.Perturb
