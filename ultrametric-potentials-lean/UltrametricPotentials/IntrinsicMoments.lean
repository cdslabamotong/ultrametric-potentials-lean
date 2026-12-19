import IndexedDisk
import StressBalance

/-!
# The metric form of the moment theorem

Corners are distinct in the disk. Equality of developed coordinates
is permitted. We prove all chord incidences from the finite face cover
and the cyclic order. No position of a crossing or sign of a moment
is supplied by the caller.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments
open Set Intrinsic
variable {X : Type*} [MetricSpace X] {n i j l r : ℕ}
  {D : X → Plane} {C : Finset X} {F : Finset (Set X)} {v : ℕ → X}
  {T : Triangulation (D ∘ v) n} {σ : Moments.Table}

theorem Clear.open_point {a b : X} (clear : Clear C a b) (G : CAT X)
    (ne : a ≠ b) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : G.seg a b t ∉ C := by
  intro marked
  have u : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have ha := G.left a b u
  have hb := G.right a b u
  have d := dist_pos.mpr ne
  apply clear _ marked
  refine ⟨(dist_pos.mp (ha.symm ▸ mul_pos ht.1 d)).symm,
    dist_pos.mp (hb.symm ▸ mul_pos (sub_pos.mpr ht.2) d),?_⟩
  linarith only [ha,hb]

namespace Indexed
variable (M : Indexed D C F v T)
include M

/-- At a noncorner in a common face of different colors, the common
face has both endpoints of the separating edge. -/
theorem on_seam {z : X} {U W : Set X} (e : T.edge l r) (hu : U ∈ F) (hw : W ∈ F)
    (a : InsideArc l r v U) (b : ¬ InsideArc l r v W) (mem : z ∈ U ∩ W) (nz : z ∉ C) :
    Between (v l) z (v r) := by
  have ne : U ≠ W := fun eq => b (eq ▸ a)
  obtain ⟨x,hx,y,hy,xm,ym,xy⟩ := M.common U hu W hw ne z mem
  have zx : z ≠ x := fun eq => nz (eq.symm ▸ hx)
  have zy : z ≠ y := fun eq => nz (eq.symm ▸ hy)
  have distinct : x ≠ y := by
    intro eq
    rw [eq,dist_self] at xy
    linarith only [xy,dist_pos.mpr zy,dist_nonneg (x:=y) (y:=z)]
  rcases M.shared_index e hu a b hx xm with ex|ex <;>
    rcases M.shared_index e hu a b hy ym with ey|ey
  · exact (distinct (ex.trans ey.symm)).elim
  · rw [← ex,← ey]; exact ⟨zx,zy,xy⟩
  · rw [← ey,← ex]
    exact ⟨zy,zx,by rw [dist_comm y x,xy,dist_comm y z,dist_comm z x,add_comm]⟩
  · exact (distinct (ex.trans ey.symm)).elim

theorem exit (hi : i ≤ n) (hj : j ≤ n) (clear : Clear C (v i) (v j)) : Exit T i j := by
  intro l r e li ir out
  let G := (M.disk.mesh.tree.piece M.disk.cell).toCAT
  have d := M.disk.mesh.charts.development G
  have cover (x : X) := M.disk.mesh.tree.cover x (mem_univ x)
  have a : ∀ W ∈ F, G.seg (v i) (v j) 0 ∈ W → InsideArc l r v W := by
    intro W _ mem
    rw [G.start] at mem
    exact ⟨i,li,ir,mem⟩
  have b : ∀ W ∈ F, G.seg (v i) (v j) 1 ∈ W → ¬ InsideArc l r v W := by
    intro W hw mem h
    rw [G.stop] at mem
    have := M.order e W hw h j hj mem
    omega
  obtain ⟨t,ht,U,hu,W,hw,left,right,mem⟩ :=
    change_cell (G.continuous_seg _ _) M.disk.closed cover (InsideArc l r v) a b
  have ne : v i ≠ v j := fun eq => by have := M.distinct i hi j hj eq; omega
  have seam := M.on_seam e hu hw left right mem (clear.open_point G ne ht)
  obtain ⟨u,hup,eq⟩ := seam.param G
  have edge := M.edge_clear e (li.trans ir)
  have A := developed_segment d G (clear.straight d) (show t ∈ Icc (0:ℝ) 1 from ⟨ht.1.le,ht.2.le⟩)
  have B := developed_segment d G (edge.straight d) (show u ∈ Icc (0:ℝ) 1 from ⟨hup.1.le,hup.2.le⟩)
  rw [eq] at B
  exact ⟨t,ht,u,hup,A.symm.trans B⟩

theorem chord (hi : i ≤ n) (hj : j ≤ n) (h : Clear C (v i) (v j)) : Chord T i j :=
  ⟨M.exit hi hj h,M.exit hj hi h.symm⟩

end Indexed

/-- The nonboundary stress conditions in Draft 3. All internal diagonals
without intermediate corners are positive. Every other diagonal has
zero stress. No sign of a boundary force is needed. -/
def DiagonalLaw (C : Finset X) (v : ℕ → X) (n : ℕ) (σ : Moments.Table) : Prop :=
  ∀ i j, i+1 < j → j ≤ n → (0 < i ∨ j < n) →
    (Clear C (v i) (v j) → 0 < σ i j) ∧ (¬ Clear C (v i) (v j) → σ i j = 0)

theorem Indexed.supported (M : Indexed D C F v T) (law : DiagonalLaw C v n σ) :
    Supported T σ := by
  constructor
  · intro i j gap jn diag
    have h := law i j gap jn diag
    by_cases clear : Clear C (v i) (v j)
    · exact ⟨(h.1 clear).le,fun _ => M.chord (by omega) jn clear⟩
    · rw [h.2 clear]
      exact ⟨le_rfl,fun e => (lt_irrefl _ e).elim⟩
  · intro k hk kn edge
    exact (law 0 k hk kn.le (Or.inr kn)).1 (M.edge_clear edge (by omega))

/-- The signed half-turn test at any chosen first corner. -/
theorem intrinsic_moments (M : Indexed D C F v T)
    (bal : Equilibrium (D ∘ v) n σ) (law : DiagonalLaw C v n σ)
    (i : ℕ) (hi : 1 < i) (bound : i ≤ n) (spoke : T.edge 0 i) :
    0 < area (D (v 0)) (D (v 1)) (D (v i)) :=
  moments_across_a_cut bal (M.supported law) i hi bound spoke

end UltrametricPotentials.Moments
