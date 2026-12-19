import Reroot

/-!
# Visibility in a positive disk

For a diagonal the open geodesic avoids the intrinsic boundary exactly
when there is no intervening corner. A chord and a side might intersect
in the development alone. All boundary tests below take place in X.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments
open Intrinsic Set
variable {X : Type*} [MetricSpace X] {n i j l r : ℕ} {C : Finset X} {v : ℕ → X}
  {F : Finset (Set X)} {D : X → Plane} {T : Triangulation (D ∘ v) n}
  {x y z : X} {A B : Plane}

theorem Clear.prefix (h : Clear C x y) (bt : Between x z y) : Clear C x z := by
  intro c mem e
  have ne : c ≠ y := by
    intro eq
    subst c
    linarith only [bt.2.2,e.2.2,dist_pos.mpr bt.2.1,dist_nonneg (x:=y) (y:=z)]
  apply h c mem
  exact ⟨e.1,ne,le_antisymm (dist_triangle x c y)
    (by linarith only [bt.2.2,e.2.2,dist_triangle c z y])⟩

theorem blend_strict {a b t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (positive : 0 < a ∨ 0 < b) : 0 < (1-t)*a+t*b := by
  have s := sub_pos.mpr ht.2
  rcases positive with pos|pos
  · exact add_pos_of_pos_of_nonneg (mul_pos s pos) (mul_nonneg ht.1.le hb)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg s.le ha) (mul_pos ht.1 pos)

namespace Indexed
variable (M : Indexed D C F v T)
include M

theorem interpolate (h : Clear C x y) (bt : Between x z y) :
    ∃ t ∈ Ioo (0:ℝ) 1, D z = point (D x) (D y) t := by
  let G := (M.disk.mesh.tree.piece M.disk.cell).toCAT
  have d := M.disk.mesh.charts.development G
  obtain ⟨t,ht,e⟩ := bt.param G
  exact ⟨t,ht,by rw [← e]; exact developed_segment d G (h.straight d) ⟨ht.1.le,ht.2.le⟩⟩

theorem cell_between {W : Set X} (hw : W ∈ F) (a : x ∈ W) (b : y ∈ W)
    (bt : Between x z y) : z ∈ W := by
  let G := (M.disk.mesh.tree.piece M.disk.cell).toCAT
  obtain ⟨t,ht,e⟩ := bt.param G
  have unit : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  obtain ⟨u,hu,atp,_⟩ := (M.disk.cell W hw).piece _ a _ b _ unit
  have eq := (G.on_segment unit atp.1 atp.2).symm.trans e
  exact eq ▸ hu

/-- A clear segment ends at z on the line AB. If the segment begins
inside a boundary interval and z belongs to a cell outside that interval,
then the open separating edge controls its initial sign. -/
theorem through_edge (e : T.edge l r) (li : l < i) (ir : i < r)
    (clear : Clear C (v i) z) (nz : z ∉ C)
    (outsideCell : ∃ W ∈ F, z ∈ W ∧ ¬ InsideArc l r v W)
    (zero : area A B (D z) = 0) (hl : 0 ≤ area A B (D (v l)))
    (hr : 0 ≤ area A B (D (v r))) (pos : 0 < area A B (D (v l)) ∨ 0 < area A B (D (v r))) :
    0 < area A B (D (v i)) := by
  let G := (M.disk.mesh.tree.piece M.disk.cell).toCAT
  have d := M.disk.mesh.charts.development G
  have sep {u : X} (bt : Between (v l) u (v r)) : 0 < area A B (D u) := by
    obtain ⟨t,ht,eq⟩ := M.interpolate (M.edge_clear e (li.trans ir)) bt
    rw [eq,along]
    exact blend_strict ht hl hr pos
  have ne : v i ≠ z := fun eq => nz (M.marks _ |>.mpr ⟨i,ir.le.trans (M.bound e),eq⟩)
  have a : ∀ W ∈ F, G.seg (v i) z 0 ∈ W → InsideArc l r v W := by
    intro W _ h
    rw [G.start] at h
    exact ⟨i,li,ir,h⟩
  have b : ∀ W ∈ F, G.seg (v i) z 1 ∈ W → ¬ InsideArc l r v W := by
    intro U hu h col
    rw [G.stop] at h
    obtain ⟨W,hw,mem,other⟩ := outsideCell
    exact (sep (M.on_seam e hu hw col other ⟨h,mem⟩ nz)).ne' zero
  obtain ⟨t,ht,U,hu,W,hw,left,right,mem⟩ := change_cell (G.continuous_seg _ _) M.disk.closed
    (fun u => M.disk.mesh.tree.cover u (mem_univ u)) (InsideArc l r v) a b
  have sign := sep (M.on_seam e hu hw left right mem (clear.open_point G ne ht))
  have eq : D (G.seg (v i) z t) = point (D (v i)) (D z) t :=
    developed_segment d G (clear.straight d) ⟨ht.1.le,ht.2.le⟩
  rw [eq,along,zero,mul_zero,add_zero] at sign
  exact pos_of_mul_pos_right sign (sub_nonneg.mpr ht.2.le)

theorem approach_side (size : 2 ≤ n) (hi : i ≤ n) (clear : Clear C (v i) z)
    (nz : z ∉ C) (sidePoint : Between (v 0) z (v n)) :
    0 ≤ area (D (v n)) (D (v 0)) (D (v i)) ∧
    (0 < i → i < n → 0 < area (D (v n)) (D (v 0)) (D (v i))) := by
  by_cases first : i = 0
  · subst i; simp
  by_cases last : i = n
  · subst i; simp
  obtain ⟨W,hw,a,b⟩ := M.edge T.root (by omega)
  have mem := M.cell_between hw a b sidePoint
  obtain ⟨u,_,eq⟩ := M.interpolate (M.edge_clear T.root (by omega)) sidePoint
  have zero : area (D (v n)) (D (v 0)) (D z) = 0 := by
    rw [flip,eq,collinear,neg_zero]
  obtain ⟨k,hk,kn,L,R,face⟩ := T.split T.root size
  have pos : 0 < area (D (v n)) (D (v 0)) (D (v k)) := by
    rw [rotate (D (v k)),rotate (D (v 0))]
    exact face
  suffices s : 0 < area (D (v n)) (D (v 0)) (D (v i)) from ⟨s.le,fun _ _ => s⟩
  rcases lt_trichotomy i k with ik|ik|ik
  · apply M.through_edge L (by omega) ik clear nz _ zero (by simp) pos.le (Or.inr pos)
    exact ⟨W,hw,mem,fun h => not_le.mpr kn (M.order L W hw h n le_rfl b).2⟩
  · exact ik.symm ▸ pos
  · apply M.through_edge R ik (by omega) clear nz _ zero pos.le (by simp) (Or.inl pos)
    exact ⟨W,hw,mem,fun h => not_le.mpr hk (M.order R W hw h 0 (Nat.zero_le _) a).1⟩

theorem avoids_base (size : 2 ≤ n) (hi : i ≤ n) (hj : j ≤ n)
    (inside : (0 < i ∧ i < n) ∨ (0 < j ∧ j < n)) (clear : Clear C (v i) (v j))
    (onChord : Between (v i) z (v j)) (onSide : Between (v 0) z (v n)) : False := by
  have nz : z ∉ C := fun hz => clear z hz onChord
  have rev : Between (v j) z (v i) :=
    ⟨onChord.2.1,onChord.1,by rw [dist_comm,onChord.2.2,dist_comm z (v j),
      dist_comm (v i) z,add_comm]⟩
  have a := M.approach_side size hi (clear.prefix onChord) nz onSide
  have b := M.approach_side size hj (clear.symm.prefix rev) nz onSide
  obtain ⟨t,ht,eq⟩ := M.interpolate clear onChord
  obtain ⟨s,_,base⟩ := M.interpolate (M.edge_clear T.root (by omega)) onSide
  have pos : 0 < area (D (v n)) (D (v 0)) (D z) := by
    rw [eq,along]
    exact blend_strict ht a.1 b.1 (inside.imp (fun h => a.2 h.1 h.2) (fun h => b.2 h.1 h.2))
  rw [flip,base,collinear,neg_zero] at pos
  exact lt_irrefl _ pos
end Indexed

/-- The open sides join each corner to its cyclic predecessor. -/
def Boundary (C : Finset X) (v : ℕ → X) (n : ℕ) (z : X) : Prop :=
  z ∈ C ∨ ∃ a ≤ n, Between (v (shift n a 0)) z (v (shift n a n))

def VisibleDiagonal (D : X → Plane) (C : Finset X) (v : ℕ → X) (n i j : ℕ) : Prop :=
  Straight D (v i) (v j) ∧ ∀ z, Between (v i) z (v j) → ¬ Boundary C v n z

theorem Indexed.visible_iff (M : Indexed D C F v T)
    (gap : i+1 < j) (jn : j ≤ n) (diag : 0 < i ∨ j < n) :
    VisibleDiagonal D C v n i j ↔ Clear C (v i) (v j) := by
  have size : 2 ≤ n := by omega
  constructor
  · exact fun h z hz bt => h.2 z bt (Or.inl hz)
  intro h
  let G := (M.disk.mesh.tree.piece M.disk.cell).toCAT
  refine ⟨h.straight (M.disk.mesh.charts.development G),?_⟩
  intro z bt e
  rcases e with hz|⟨a,ha,sidePoint⟩
  · exact h z hz bt
  obtain ⟨b,hb,eb⟩ := shift_surj ha (show i ≤ n by omega)
  obtain ⟨c,hc,ec⟩ := shift_surj ha jn
  have inside : (0 < b ∧ b < n) ∨ (0 < c ∧ c < n) := by
    unfold shift at eb ec
    split_ifs at eb ec <;> omega
  rw [← eb,← ec] at h bt
  exact (M.reindexed size a ha).avoids_base size hb hc inside h bt sidePoint

def VisibleStress (D : X → Plane) (C : Finset X) (v : ℕ → X) (n : ℕ) (σ : Table) : Prop :=
  ∀ i j, i+1 < j → j ≤ n → (0 < i ∨ j < n) →
    (VisibleDiagonal D C v n i j → 0 < σ i j) ∧ (¬ VisibleDiagonal D C v n i j → σ i j = 0)

theorem Indexed.visible_stress_iff (M : Indexed D C F v T) {σ : Table} :
    VisibleStress D C v n σ ↔ DiagonalLaw C v n σ := by
  unfold VisibleStress DiagonalLaw
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  apply forall_congr'
  intro gap
  apply forall_congr'
  intro jn
  apply forall_congr'
  intro diag
  rw [M.visible_iff gap jn diag]

end UltrametricPotentials.Moments
