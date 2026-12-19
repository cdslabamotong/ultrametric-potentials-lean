import InductionBounds
import SeamDistance
/-! Tight directed closing traces on the two smaller quotients, including the change of parameter. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j k l m r a b : ℕ} {M : Model n} {H : Pattern n} {p : Config}
  {A B C : Arm (Fin (n+1))} {L R : Faces} {I J : Finset ℕ}
variable {Y : Type*} [MetricSpace Y] {T : Pattern m} {s : Part M a b T A}
    {v : Fin (n+1) → Y} {u : Fin (n+1) → Fin (n+1) → ℝ}
    {K t : ℝ} {J : Interpolation Y}

/-- The witness-level form of Reduce.Solution on a positive disk. -/
structure Realizes (M : Model n) (v : Fin (n+1) → Y)
    (u : Fin (n+1) → Fin (n+1) → ℝ) (K : ℝ) (J : Interpolation Y) (f : M.Space → Y) : Prop where
  lip : ∀ x y, dist (f x) (f y) ≤ K * dist x y
  mark : ∀ k ≤ n, f (M.mark k) = v (index n k)
  side : ∀ k l, RimSide n k l →
    cornerDist M.pattern.faces n M.p k l = u (index n k) (index n l) →
    ∀ t ∈ Set.Icc (0:ℝ) 1, f (M.put (edgePoint k l t)) = J.path (v (index n k)) (v (index n l)) t

theorem solution_iff :
    Solution M.pattern M.p v u K J ↔ ∃ f, Realizes M v u K J f := by
  constructor
  · rintro ⟨f,h,e,r⟩
    exact ⟨f,h,e,r⟩
  rintro ⟨f,h,e,r⟩
  exact ⟨f,h,e,r⟩

def Part.values (_s : Part M a b T A) (v : Fin (n+1) → Y) : Fin (m+1) → Y :=
  fun x => v (visit n a x.val)

def Part.bounds (_s : Part M a b T A) (u : Fin (n+1) → Fin (n+1) → ℝ) :
    Fin (m+1) → Fin (m+1) → ℝ := fun x y => u (visit n a x.val) (visit n a y.val)

theorem unit_reverse (ht : t ∈ Set.Icc (0:ℝ) 1) : 1-t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

namespace Part
variable (q : Part M a b T A)

omit [MetricSpace Y] in
theorem at_local (hk : k ≤ m) : q.values v (index m k) = v (visit n a k) := by
  simp only [values,index,min_eq_left hk]

theorem bound_local (hk : k ≤ m) (hl : l ≤ m) :
    q.bounds u (index m k) (index m l) = u (visit n a k) (visit n a l) := by
  simp only [bounds,index,min_eq_left hk,min_eq_left hl]

theorem closing_trace {f : q.child.Space → Y} (input : ChildInput q u)
    (h : Realizes q.child (q.values v) (q.bounds u) K J f) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    f (q.child.put (edgePoint m 0 t)) = J.path (v (index n b)) (v (index n a)) t := by
  have g := h.side m 0 (.inr ⟨rfl,rfl⟩) input.tight t ht
  rw [q.at_local le_rfl,q.at_local (Nat.zero_le _),q.last,visit_zero q.start] at g
  exact g

theorem base_trace {f : q.child.Space → Y} (input : ChildInput q u)
    (h : Realizes q.child (q.values v) (q.bounds u) K J f) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    f (q.child.put (edgePoint 0 m t)) = J.path (v (index n a)) (v (index n b)) t := by
  rw [reverse_point,q.closing_trace input h (unit_reverse ht),J.reverse _ _ t ht]

end Part

namespace Division
variable (d : Division M i j) {f : d.left.child.Space → Y} {g : d.right.child.Space → Y}

/-- Agreement on the entire shared edge, parameterized from i to j. -/
theorem seam_agreement (l : ChildInput d.left u) (r : ChildInput d.right u)
    (F : Realizes d.left.child (d.left.values v) (d.left.bounds u) K J f)
    (G : Realizes d.right.child (d.right.values v) (d.right.bounds u) K J g)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    f (d.left.child.put (edgePoint 0 (j-i) t)) =
      g (d.right.child.put (edgePoint 0 (n+1-(j-i)) (1-t))) := by
  rw [d.left.base_trace l F ht,d.right.base_trace r G (unit_reverse ht),J.reverse _ _ t ht]

theorem compatible (l : ChildInput d.left u) (r : ChildInput d.right u)
    (F : Realizes d.left.child (d.left.values v) (d.left.bounds u) K J f)
    (G : Realizes d.right.child (d.right.values v) (d.right.bounds u) K J g)
    (x : d.left.child.Space) (y : d.right.child.Space)
    (h : d.left.embed x = d.right.embed y) : f x = g y := by
  obtain ⟨t,ht,rfl,rfl⟩ := (d.seam x y).mp h
  exact d.seam_agreement l r F G ht

end Division

end UltrametricPotentials.Moments.Flip
