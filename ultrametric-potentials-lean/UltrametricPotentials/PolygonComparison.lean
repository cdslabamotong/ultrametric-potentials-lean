import PolygonMetric

/-!
# Nonexpanding comparison without boundary order

A supplement to Draft 11, for the metric question raised by Federico
Wolenski, arXiv:1808.09734, Conjectures 1.2 and 3.31. No cyclic order,
injectivity or angle hypotheses are needed here. The source is given
in the project's intrinsic polygon model. The target may be any
nonempty compact CAT(0) space in the project's comparison convention.

This file does not formalize a translation of every polygon in the
reference into the model, or any assertion about Teichmüller spaces.
-/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Intrinsic.OrderFree
open Finset

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  {v : X → Plane} {C : Finset X} {F : Finset (Set X)}

/-- To test a vertex assignment it suffices to test straight pairs. -/
theorem all_pairs (src : Polygon v C F) (g : C → Y)
    (short : ∀ i j : C, Straight v i.val j.val → dist (g i) (g j) ≤ dist i.val j.val) :
    ∀ i j : C, dist (g i) (g j) ≤ dist i.val j.val := by
  classical
  intro a b
  by_contra bad
  let T := (univ : Finset (C × C)).filter fun p =>
    ¬ dist (g p.1) (g p.2) ≤ dist p.1.val p.2.val
  have mem {i j : C} (no : ¬ dist (g i) (g j) ≤ dist i.val j.val) :
      (i,j) ∈ T := mem_filter.mpr ⟨mem_univ _,no⟩
  obtain ⟨⟨p,q⟩,hpq,hm⟩ := T.exists_min_image
    (fun z => dist z.1.val z.2.val) ⟨(a,b),mem bad⟩
  have no : ¬ dist (g p) (g q) ≤ dist p.val q.val := (mem_filter.mp hpq).2
  have dev := src.mesh.charts.development (src.mesh.tree.piece src.mesh.cell).toCAT
  obtain ⟨c,hc,u,w,eq⟩ := dev.bend p.val q.val (fun e => no (short p q e))
  let k : C := ⟨c,hc⟩
  have left : dist (g p) (g k) ≤ dist p.val c := by
    by_contra n
    have m : dist p.val q.val ≤ dist p.val c := hm (p,k) (mem n)
    linarith only [m,eq,dist_pos.mpr w]
  have right : dist (g k) (g q) ≤ dist c q.val := by
    by_contra n
    have m : dist p.val q.val ≤ dist c q.val := hm (k,q) (mem n)
    linarith only [m,eq,dist_pos.mpr u.symm]
  apply no
  rw [eq]
  exact (dist_triangle (g p) (g k) (g q)).trans (add_le_add left right)

variable [CompactSpace Y] [Nonempty Y]

/-- A single map gives the comparison at every point for every vertex. -/
theorem full_map (src : Polygon v C F) (dest : CAT Y) (g : C → Y)
    (short : ∀ i j : C, Straight v i.val j.val → dist (g i) (g j) ≤ dist i.val j.val) :
    ∃ f : X → Y, (∀ i : C, f i.val = g i) ∧
      (∀ x y, dist (f x) (f y) ≤ dist x y) ∧
      ∀ x (i : C), dist (f x) (g i) ≤ dist x i.val := by
  obtain ⟨f,hf,lip⟩ := polygon_extension src dest (Finset.Subset.refl C) g
    (all_pairs src g short)
  refine ⟨f,hf,lip,?_⟩
  intro x i
  rw [← hf i]
  exact lip _ _

/-- The three distinguished vertices can be chosen in any order. -/
theorem three_vertices (src : Polygon v C F) (dest : CAT Y) (g : C → Y)
    (short : ∀ i j : C, Straight v i.val j.val → dist (g i) (g j) ≤ dist i.val j.val)
    (a : Fin 3 → C) (x : X) :
    ∃ y : Y, ∀ i : Fin 3, dist y (g (a i)) ≤ dist x (a i).val := by
  obtain ⟨f,_,_,h⟩ := full_map src dest g short
  exact ⟨f x,fun i => h x (a i)⟩

/-- For a polygonal target, its triangle assembly supplies CAT(0). -/
theorem polygon_target {w : Y → Plane} {D : Finset Y} {G : Finset (Set Y)}
    (src : Polygon v C F) (dst : Polygon w D G) (g : C → Y)
    (short : ∀ i j : C, Straight v i.val j.val → dist (g i) (g j) ≤ dist i.val j.val)
    (a : Fin 3 → C) (x : X) :
    ∃ y : Y, ∀ i : Fin 3, dist y (g (a i)) ≤ dist x (a i).val :=
  three_vertices src (dst.mesh.tree.piece dst.mesh.cell).toCAT g short a x

#print axioms full_map
#print axioms three_vertices
#print axioms polygon_target

end UltrametricPotentials.Intrinsic.OrderFree
