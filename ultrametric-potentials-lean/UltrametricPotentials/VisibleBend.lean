import ChordHeight
/-! Produce the actual adjacent faces, the two material subsegments,
their intersection in the open edge, and the strict slope drop. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j a b c d : ℕ} {M : Model n} {s t u : ℝ} {U V : Set M.Space}

theorem affine_rises {a b c i j : Plane} {w : Plane → ℝ} (st : s < t) (tu : t < u)
    (rise : interp w a b c (point i j s) < interp w a b c (point i j t)) :
    interp w a b c (point i j t) < interp w a b c (point i j u) := by
  have pos : 0 < slope (interp w a b c) i j s t :=
    div_pos (sub_pos.mpr rise) (sub_pos.mpr st)
  rw [slope_affine _ _ _ _ _ _ st,← slope_affine _ _ _ _ _ _ tu] at pos
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr tu)).mp pos)

/-- The intervals in this witness are in the disk itself. -/
structure BendAt (M : Model n) (i j a b c d : ℕ) (s t u : ℝ) : Prop where
  first : ({a,b,c} : Finset ℕ) ∈ M.pattern.faces
  second : ({a,d,b} : Finset ℕ) ∈ M.pattern.faces
  pos : PairPos (M.p a) (M.p b) (M.p c) (M.p d)
  left : Gap M i j s t
  right : Gap M i j t u
  incoming : ∀ r ∈ Set.Icc s t, traceAt M i j r ∈ M.tile {a,b,c}
  outgoing : ∀ r ∈ Set.Icc t u, traceAt M i j r ∈ M.tile {a,d,b}
  crossing : ∃ r ∈ Set.Ioo (0:ℝ) 1, M.dev (traceAt M i j t) = point (M.p a) (M.p b) r
  down : Downward (M.p i) (M.p j) (M.p a) (M.p b) (M.p c) (M.p d) s t u

namespace Missing
variable (h : Missing M i j)
include h

theorem bend_at_peak (left : Gap M i j s t) (right : Gap M i j t u)
    (inc : profile M i j s < profile M i j t) (dec : profile M i j u ≤ profile M i j t) :
    ∃ a b c d, BendAt M i j a b c d s t u := by
  obtain ⟨U,m,inU⟩ := left.one_tile
  obtain ⟨V,k,inV⟩ := right.one_tile
  have st := left.2.1
  have tu := right.2.1
  have ht : t ∈ Set.Ioo (0:ℝ) 1 := ⟨left.1.trans_lt st,tu.trans_le right.2.2.1⟩
  have hs : s ∈ Set.Icc (0:ℝ) 1 := ⟨left.1,(st.trans ht.2).le⟩
  have hu : u ∈ Set.Icc (0:ℝ) 1 := ⟨(ht.1.trans tu).le,right.2.2.1⟩
  have unit := Set.Ioo_subset_Icc_self ht
  have x := inU s ⟨le_rfl,st.le⟩
  have y := inV u ⟨tu.le,le_rfl⟩
  have z : traceAt M i j t ∈ U ∩ V := ⟨inU _ ⟨st.le,le_rfl⟩,inV _ ⟨le_rfl,tu.le⟩⟩
  have ne : U ≠ V := by
    rintro rfl
    obtain ⟨A,f,rfl⟩ := M.mem_faces.mp m
    obtain ⟨a,b,c,_,ab,bc,_,rfl⟩ := M.pattern.split.face f
    have p := M.pos a b c ab bc f
    rw [h.affine_on f p hs x,h.affine_on f p unit z.1] at inc
    rw [h.affine_on f p hu y,h.affine_on f p unit z.1] at dec
    exact (not_lt_of_ge dec) (affine_rises st tu inc)
  obtain ⟨a,b,c,d,f,g,rfl,rfl,p,edge⟩ := facing m k ne z (h.unmarked ht)
  refine ⟨a,b,c,d,f,g,p,left,right,inU,inV,edge,?_⟩
  have line : area (M.p b) (M.p a) (point (M.p i) (M.p j) t) = 0 := by
    obtain ⟨r,_,e⟩ := edge
    rw [← h.develop unit,e,flip,collinear,neg_zero]
  rw [h.affine_on f p.abc hs x,h.affine_on f p.abc unit z.1] at inc
  rw [h.affine_on g p.adb hu y,h.affine_on f p.abc unit z.1] at dec
  refine first_peak p st tu line ?_ inc dec
  have mem : point (M.p i) (M.p j) u ∈ tri (M.p a) (M.p d) (M.p b) := by
    rw [← h.develop hu,← tile_image M g]
    exact ⟨_,y,rfl⟩
  refine lt_of_le_of_ne ((tri_test p.adb).mp mem).2.2 ?_
  intro zero
  rw [← seam_equal p _ zero.symm] at dec
  exact (not_lt_of_ge dec) (affine_rises st tu inc)

/-- The earliest maximum among the endpoints and crossings gives a
downward bend. Later maxima are allowed to have equal value. -/
theorem peak : ∃ a b c d s t u, BendAt M i j a b c d s t u ∧
    CrossAt M i j t ∧ (∀ v ∈ h.knots, profile M i j v ≤ profile M i j t) ∧
    (∀ v ∈ h.knots, v < t → profile M i j v < profile M i j t) := by
  obtain ⟨s,t,u,hit,l,r,inc,dec,top,early⟩ := h.first_max (profile M i j)
    h.at_ends.1 h.at_ends.2 (fun _ => h.positive_crossing)
  obtain ⟨a,b,c,d,g⟩ := h.bend_at_peak l r inc dec
  exact ⟨a,b,c,d,s,t,u,g,hit,top,early⟩

end Missing

/-- There is a strictly improving legal flip, preserving intrinsic
travel between every two material points. No crossing data is assumed. -/
theorem task_B_realized (ij : i < j) (jn : j ≤ n)
    (visible : VisibleDiagonal M.dev M.marks M.mark n i j)
    (absent : ¬ Link M.pattern.faces i j) :
    ∃ a b c d s t u, BendAt M i j a b c d s t u ∧
      ConvexQuad (M.p a) (M.p b) (M.p c) (M.p d) ∧
      pairCost (height (M.p i) (M.p j)) (M.p d) (M.p c) (M.p a) (M.p b) <
        pairCost (height (M.p i) (M.p j)) (M.p a) (M.p b) (M.p c) (M.p d) ∧
      ∀ x y : M.Space, travel (newCells M a b c d) M.dev x y = dist x y := by
  obtain ⟨a,b,c,d,s,t,u,g,_⟩ := (Missing.mk ij jn visible absent).peak
  exact ⟨a,b,c,d,s,t,u,g,task_A_realized M g.first g.second g.pos g.down⟩

end UltrametricPotentials.Moments.Flip

