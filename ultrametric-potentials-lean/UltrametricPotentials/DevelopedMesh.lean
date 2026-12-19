import Gluing
import FlatDiskExtension

/-!
# Finite assemblies of convex Euclidean cells

The ambient metric is intrinsic. Leaves are closed cells and each gluing has
a convex seam with the length formula in MetricPieces.lean. At a noncorner
of an edge the two cells lie on opposite sides of its developed line and
the edge contains a relatively open interval about the point.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Intrinsic
open Set Filter Topology

variable {X : Type*} [MetricSpace X] {F : Finset (Set X)} {C : Finset X}
  {U V : Set X} {v : X → Plane} {z : X}

inductive Assembly (F : Finset (Set X)) : Set X → Prop
  | face {U : Set X} : U ∈ F → Assembly F U
  | glue {U V : Set X} : Assembly F U → Assembly F V → Seam U V → Assembly F (U ∪ V)

def Opposite (v : X → Plane) (U V : Set X) (z : X) : Prop :=
  ∃ n : Plane, 0 < sq n ∧
    (∀ a ∈ U, dot n (rel (v z) (v a)) ≤ 0) ∧
    (∀ b ∈ V, 0 ≤ dot n (rel (v z) (v b))) ∧
    ∃ r : ℝ, 0 < r ∧ ∀ q : Plane, dot n (rel (v z) q) = 0 →
      distSq (v z) q < r^2 → ∃ w ∈ U ∩ V, v w = q

structure Mesh (v : X → Plane) (C : Finset X) (F : Finset (Set X)) : Prop where
  closed : ∀ U ∈ F, IsClosed U
  cell : ∀ U ∈ F, Cell v U
  tree : Assembly F univ
  sides : ∀ U ∈ F, ∀ V ∈ F, U ≠ V → ∀ z ∈ U ∩ V, z ∉ C → Opposite v U V z

theorem Assembly.cover (h : Assembly F U) : ∀ x ∈ U, ∃ W ∈ F, x ∈ W := by
  induction h with
  | face f => exact fun _ hx => ⟨_,f,hx⟩
  | glue _ _ _ l r =>
    intro x hx
    exact hx.elim (l x) (r x)

theorem Assembly.piece (h : Assembly F U) (cells : ∀ W ∈ F, Cell v W) : Piece U := by
  induction h with
  | face f => exact (cells _ f).piece
  | glue _ _ seam l r => exact l.glue r seam

theorem Assembly.short (h : Assembly F U) (cells : ∀ W ∈ F, Cell v W) :
    ∀ a ∈ U, ∀ b ∈ U, distSq (v a) (v b) ≤ dist a b^2 := by
  induction h with
  | face f => exact fun a ha b hb => Eq.le ((cells _ f).1 a ha b hb)
  | @glue U V _ _ seam l r =>
    have mixed (a b : X) (ha : a ∈ U) (hb : b ∈ V) :
        distSq (v a) (v b) ≤ dist a b^2 := by
      obtain ⟨p,hp,e⟩ := seam.cross a ha b hb
      by_cases ea : a = p
      · subst a; exact r _ hp.2 _ hb
      by_cases eb : p = b
      · subst b; exact l _ ha _ hp.1
      rw [e]
      exact plane_triangle (dist_pos.mpr ea) (dist_pos.mpr eb) (l _ ha _ hp.1) (r _ hp.2 _ hb)
    intro a ha b hb
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact l _ ha _ hb
    · exact mixed _ _ ha hb
    · rw [distSq_comm,dist_comm]; exact mixed _ _ hb ha
    · exact r _ ha _ hb

theorem Mesh.short (m : Mesh v C F) (a b : X) : distSq (v a) (v b) ≤ dist a b^2 :=
  m.tree.short m.cell a (mem_univ _) b (mem_univ _)

theorem Mesh.continuous (m : Mesh v C F) : Continuous v := by
  rw [Metric.continuous_iff]
  intro b ε pos
  refine ⟨ε,pos,?_⟩
  intro a lt
  have d := m.short a b
  unfold distSq at d
  have l := (sq_lt_sq₀ dist_nonneg pos.le).mpr lt
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff]
  constructor
  · apply (sq_lt_sq₀ (abs_nonneg _) pos.le).mp
    rw [sq_abs]; linarith only [d,l,sq_nonneg ((v a).2-(v b).2)]
  · apply (sq_lt_sq₀ (abs_nonneg _) pos.le).mp
    rw [sq_abs]; linarith only [d,l,sq_nonneg ((v a).1-(v b).1)]

theorem line_crossing {a b z n : Plane}
    (ha : dot n (rel z a) ≤ 0) (hb : 0 ≤ dot n (rel z b)) :
    ∃ t ∈ Icc (0:ℝ) 1, dot n (rel z (lin (1-t) t a b)) = 0 := by
  let f := fun t : ℝ => (1-t)*dot n (rel z a) + t*dot n (rel z b)
  have c : Continuous f := ((continuous_const.sub continuous_id).mul continuous_const).add
    (continuous_id.mul continuous_const)
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc zero_le_one c.continuousOn
    (show (0:ℝ) ∈ Icc (f 0) (f 1) from ⟨by simpa [f] using ha,by simpa [f] using hb⟩)
  refine ⟨t,ht,?_⟩
  simp only [f,dot,rel,lin] at *
  linarith only [e]

end UltrametricPotentials.Intrinsic
