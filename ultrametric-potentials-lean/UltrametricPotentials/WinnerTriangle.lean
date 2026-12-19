import GoodFamily
import TightTriangle
import FlatLimit

/-!
# Draft 7, Section 6.1. The positive three-corner minimum

Lean indexes the last occurrence, so a triangle has n = 2. There are
no nonboundary pairs. Stationarity forces all three sides to be tight.
The map in Section 3 is then evaluated on the actual intrinsic disk.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset Filter Topology
open scoped Classical

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {X : Model n}
  {w cap : Moments.Table} {z : Presentation n}

namespace SelectedTriangle
variable {M : Model 2} {labels : Fin 3 → Fin q}

def site (M : Model 2) (labels : Fin 3 → Fin q) (i : ℕ) : Tight.Corner q :=
  ⟨M.p i, labels (index 2 i)⟩

theorem side (lt : i < j) (le : j ≤ 2) : IsSide 2 i j := by
  unfold IsSide
  omega

theorem tight (winner : Winner (occurrenceCosts D labels) cap w (M.pattern,M.p))
    (hw : PositiveWeights 2 w) (lt : i < j) (le : j ≤ 2) :
    Tight.Edge D.table (site M labels i) (site M labels j) := by
  obtain ⟨old,loc,_⟩ := positive_comparisons winner M.pos
  have slack : Slack 2 (occurrenceCosts D labels) (corners M.mark) :=
    fun _ _ l h e => (e (side l h)).elim
  have eq := (angles_and_sides M.indexed M.matching.triangular le_rfl hw old slack loc).2
    i j lt le (side lt le)
  have step : dist (M.mark i) (M.mark j) = length (M.p i) (M.p j) :=
    (M.dist_mark (lt.le.trans le) le).trans (side_distance M.pattern _ lt le (side lt le))
  have pos : 0 < dist (M.mark i) (M.mark j) :=
    dist_pos.mpr (fun e => lt.ne (M.distinct (lt.le.trans le) le e))
  change dist (M.mark i) (M.mark j) = occurrenceCosts D labels i j at eq
  change 0 < occurrenceCosts D labels i j ∧
    distSq (M.p i) (M.p j) = occurrenceCosts D labels i j ^ 2
  rw [← eq, step]
  exact ⟨pos.trans_eq step, (length_sq _ _).symm⟩

theorem full_tile (M : Model 2) (x : M.Space) : x ∈ M.tile {0,1,2} := by
  obtain ⟨A,m,h⟩ := M.raw_mem x
  apply enlarge h
  intro i hi
  have le := mem_vertices.mp (M.pattern.face_bound m hi)
  simp only [mem_insert, mem_singleton]
  omega

theorem inside (M : Model 2) (labels : Fin 3 → Fin q) (x : M.Space) :
    Tight.inTriangle (site M labels 0) (site M labels 1) (site M labels 2) (M.dev x) := by
  have hx : M.dev x ∈ Reduce.tri (M.p 0) (M.p 1) (M.p 2) := by
    rw [← triangle_image (by decide : 0 < 1) (by decide : 1 < 2) le_rfl]
    exact ⟨M.raw x, full_tile M x, rfl⟩
  obtain ⟨s,t,hs,ht,hst,e⟩ := hx
  exact ⟨s,t,hs,ht,hst,e.symm⟩

theorem on_disk {φ : UltrametricPotentials.Coordinates q}
    (h : Tight.IsTriangleMap D.table (site M labels 0) (site M labels 1) (site M labels 2) φ) :
    CoordinateMap M D labels (φ ∘ M.dev) := by
  have vertex (a : ℕ) (ha : a ≤ 2) :
      φ (M.p a) = UltrametricPotentials.vertex (labels (index 2 a)) := by
    rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl
    · exact h.vertices.1
    · exact h.vertices.2.1
    exact h.vertices.2.2
  refine ⟨fun x => h.nonneg _ (inside M labels x), fun x => h.sum_one _, ?_, ?_, ?_⟩
  · intro a ha
    rw [Function.comp_apply, M.dev_mark ha, vertex a ha]
  · intro a b s _ t ht
    have bd : a ≤ 2 ∧ b ≤ 2 := by unfold RimSide at s; omega
    have step : M.dev (M.put (edgePoint a b t)) = interpolate (M.p a) (M.p b) t := by
      rw [Model.dev, M.raw_put (rim_in_domain M.pattern s ht), on_edge bd.1 bd.2]
      rfl
    funext k
    rw [Function.comp_apply, step, h.affine, vertex a bd.1, vertex b bd.2]
    rfl
  intro c x y
  rw [Function.comp_apply, Function.comp_apply, cut_diff]
  apply (le_cutNorm D.size D.table _ c).trans
  have e : euclidean (M.dev x) (M.dev y) = dist x y := by
    rw [M.tile_dist (FlatLimit.one_face M.pattern) (full_tile M x) (full_tile M y)]
    obtain ⟨nn,sq⟩ := euclidean_spec (M.dev x) (M.dev y)
    exact (sq_eq_sq₀ nn (Real.sqrt_nonneg _)).mp (sq.trans (length_sq _ _).symm)
  rw [← e]
  exact h.norm _ (Real.sqrt_nonneg _) (Real.sq_sqrt (by norm_num)) _ _

theorem coordinates (winner : Winner (occurrenceCosts D labels) cap w (M.pattern,M.p))
    (hw : PositiveWeights 2 w) : ∃ φ, CoordinateMap M D labels φ := by
  have face : Tight.Face D.table (site M labels 0) (site M labels 1) (site M labels 2) :=
    ⟨tight winner hw (by decide) (by decide), tight winner hw (by decide) le_rfl,
      tight winner hw (by decide) le_rfl⟩
  exact ⟨_, on_disk (Tight.tight_triangle D.ultra face)⟩

end SelectedTriangle

/-- Every positive selected minimum, including the triangle case. -/
theorem positive_winner_solution (winner : Winner (occurrenceCosts D lab) cap w z)
    (pos : StrictFaces z.1.faces z.2) (hw : PositiveWeights n w)
    (ih : SmallerCoordinates n D) :
    Solution z.1 z.2 (targets D lab) (costs D lab) diskK (MassVector.affine D) := by
  have h : ∃ φ, CoordinateMap (Model.mk z.1 z.2 pos) D lab φ := by
    rcases z.1.size.eq_or_lt with e | lt
    · subst n
      exact SelectedTriangle.coordinates winner hw
    exact selected_coordinates lab winner pos lt hw ih
  obtain ⟨_,hφ⟩ := h
  exact (solution_iff (M:=Model.mk z.1 z.2 pos)).mpr ⟨_, hφ.realizes⟩

end UltrametricPotentials.Moments.Flip
