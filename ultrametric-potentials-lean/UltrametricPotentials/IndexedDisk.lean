import PolygonMetric
import CutTriangulation

/-!
# Relating boundary order to the intrinsic metric of Section 4

These are incidence data for a positive triangulation. Distinct corner
occurrences can develop to the same point. A triangle containing a
corner strictly between the ends of a diagonal cannot also contain a
corner in the opposite open boundary interval. Adjacent cells in the
disk meet in common faces, irrespective of overlaps of their images.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments
open Set Intrinsic
variable {X : Type*} [MetricSpace X] {n i j l r : ℕ}
  {D : X → Plane} {C : Finset X} {F : Finset (Set X)} {v : ℕ → X}
  {T : Triangulation (D ∘ v) n}

def InsideArc (l r : ℕ) (v : ℕ → X) (W : Set X) : Prop :=
  ∃ i, l < i ∧ i < r ∧ v i ∈ W

structure Indexed (D : X → Plane) (C : Finset X) (F : Finset (Set X)) (v : ℕ → X)
    (T : Triangulation (D ∘ v) n) : Prop where
  disk : Polygon D C F
  marks : ∀ x, x ∈ C ↔ ∃ a ≤ n, v a = x
  distinct : ∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j
  bound : ∀ {l r}, T.edge l r → r ≤ n
  edge : ∀ {l r}, T.edge l r → l < r → ∃ W ∈ F, v l ∈ W ∧ v r ∈ W
  order : ∀ {l r}, T.edge l r → ∀ W ∈ F, InsideArc l r v W →
    ∀ b ≤ n, v b ∈ W → l ≤ b ∧ b ≤ r
  extreme : ∀ W ∈ F, ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a ∈ W → b ∈ W → c ∈ W →
    a ≠ b → c ≠ a → c ≠ b → area (D a) (D b) (D c) ≠ 0
  common : ∀ U ∈ F, ∀ W ∈ F, U ≠ W → ∀ z ∈ U ∩ W,
    ∃ a ∈ C, ∃ b ∈ C, a ∈ U ∩ W ∧ b ∈ U ∩ W ∧ dist a b = dist a z + dist z b

/-- For a nonboundary pair this says its open geodesic contains no corner.
The straightness of such a geodesic will be deduced. -/
def Clear (C : Finset X) (a b : X) : Prop :=
  ∀ c ∈ C, ¬ Between a c b

theorem Clear.symm {a b : X} (h : Clear C a b) : Clear C b a := by
  intro c hc e
  apply h c hc
  exact ⟨e.2.1,e.1,by rw [dist_comm a b,e.2.2,dist_comm b c,dist_comm c a,add_comm]⟩

theorem Clear.straight {a b : X} (h : Clear C a b) (d : Development D C) : Straight D a b := by
  by_contra bad
  obtain ⟨c,hc,e⟩ := d.bend _ _ bad
  exact h c hc e

namespace Indexed
variable (M : Indexed D C F v T)

include M in
theorem edge_clear (e : T.edge l r) (lr : l < r) : Clear C (v l) (v r) := by
  let G := (M.disk.mesh.tree.piece M.disk.cell).toCAT
  have dev := M.disk.mesh.charts.development G
  obtain ⟨W,hw,a,b⟩ := M.edge e lr
  have cell := M.disk.cell W hw
  have ab := cell.1 _ a _ b
  have rn := M.bound e
  have ln := lr.le.trans rn
  intro c hc h
  obtain ⟨t,ht,eq⟩ := h.param G
  have unit : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  obtain ⟨z,hz,atp,_⟩ := cell.piece _ a _ b _ unit
  have id : c = z := eq.symm.trans (G.on_segment unit atp.1 atp.2)
  have ac := (M.marks _).mpr ⟨l,ln,rfl⟩
  have bc := (M.marks _).mpr ⟨r,rn,rfl⟩
  have ne : v l ≠ v r := fun he => lr.ne (M.distinct l ln r rn he)
  apply M.extreme W hw _ ac _ bc c hc a b (id.symm ▸ hz) ne h.1 h.2.1
  rw [← eq,developed_segment dev G ab unit]
  exact collinear _ _ _

include M in
/-- A corner in both a cell of the chosen interval and one outside
it is necessarily one of the endpoints. -/
theorem shared_index {U W : Set X} {a : X} (e : T.edge l r) (hu : U ∈ F)
    (left : InsideArc l r v U) (right : ¬ InsideArc l r v W)
    (ha : a ∈ C) (mem : a ∈ U ∩ W) : a = v l ∨ a = v r := by
  obtain ⟨i,hi,rfl⟩ := (M.marks a).mp ha
  obtain ⟨li,ir⟩ := M.order e U hu left i hi mem.1
  rcases li.eq_or_lt with eq|lt
  · exact Or.inl (congrArg v eq.symm)
  rcases ir.eq_or_lt with eq|lt'
  · exact Or.inr (congrArg v eq)
  exact (right ⟨i,lt,lt',mem.2⟩).elim

end Indexed

/-- Connectedness applied to a finite closed cover colored by a
predicate on the faces. The input endpoints belong to only one color each. -/
theorem change_cell {P : ℝ → X} (c : ContinuousOn P (Icc (0:ℝ) 1))
    (closed : ∀ W ∈ F, IsClosed W) (cover : ∀ x, ∃ W ∈ F, x ∈ W)
    (color : Set X → Prop) (a : ∀ W ∈ F, P 0 ∈ W → color W)
    (b : ∀ W ∈ F, P 1 ∈ W → ¬ color W) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∃ U ∈ F, ∃ W ∈ F, color U ∧ ¬ color W ∧ P t ∈ U ∩ W := by
  classical
  let J := Icc (0:ℝ) 1
  let times (W : Set X) := J ∩ P ⁻¹' W
  have cl (W : Set X) (h : W ∈ F) : IsClosed (times W) :=
    c.preimage_isClosed_of_isClosed isClosed_Icc (closed W h)
  let left := F.filter color
  let right := F.filter (fun W => ¬ color W)
  let L := ⋃ W ∈ (↑left : Set (Set X)), times W
  let R := ⋃ W ∈ (↑right : Set (Set X)), times W
  have lc : IsClosed L := left.finite_toSet.isClosed_biUnion
    (fun W h => cl W (Finset.mem_filter.mp h).1)
  have rc : IsClosed R := right.finite_toSet.isClosed_biUnion
    (fun W h => cl W (Finset.mem_filter.mp h).1)
  have union : J ⊆ L ∪ R := by
    intro t ht
    obtain ⟨W,hw,e⟩ := cover (P t)
    by_cases h : color W
    · exact Or.inl (mem_iUnion₂.mpr ⟨W,Finset.mem_filter.mpr ⟨hw,h⟩,ht,e⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨W,Finset.mem_filter.mpr ⟨hw,h⟩,ht,e⟩)
  obtain ⟨U,hu,au⟩ := cover (P 0)
  obtain ⟨W,hw,bw⟩ := cover (P 1)
  have h0 : (0:ℝ) ∈ J := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ J := ⟨zero_le_one,le_rfl⟩
  have z : (0:ℝ) ∈ L := mem_iUnion₂.mpr ⟨U,Finset.mem_filter.mpr ⟨hu,a U hu au⟩,h0,au⟩
  have o : (1:ℝ) ∈ R := mem_iUnion₂.mpr ⟨W,Finset.mem_filter.mpr ⟨hw,b W hw bw⟩,h1,bw⟩
  obtain ⟨t,ht,lt,rt⟩ := isPreconnected_closed_iff.mp
    (show IsPreconnected J from isPreconnected_Icc) L R lc rc union ⟨0,h0,z⟩ ⟨1,h1,o⟩
  obtain ⟨A,ha,_,pa⟩ := mem_iUnion₂.mp lt
  obtain ⟨B,hb,_,pb⟩ := mem_iUnion₂.mp rt
  obtain ⟨af,ac⟩ := Finset.mem_filter.mp ha
  obtain ⟨bf,bc⟩ := Finset.mem_filter.mp hb
  change P t ∈ A at pa
  change P t ∈ B at pb
  refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,A,af,B,bf,ac,bc,pa,pb⟩
  · rintro eq; rw [← eq] at pb; exact bc (a B bf pb)
  · rintro eq; rw [eq] at pa; exact b A af pa ac

end UltrametricPotentials.Moments
