import UniformDegeneration
import MinimumEquilibrium

/-!
# Links with the metric and feasibility definitions used in Sections 5.2–5.4
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Collapse
open Finset Perturb Vary Filter Topology
open scoped Classical
variable {X : Type*} {F : Finset (Set X)} {D E : X → Plane} {a b c : X}
  {k n i j : ℕ} {s t ε : ℝ} {p q : Config}
variable {K : Faces}


def cornerDist (K : Faces) (n : ℕ) (p : Config) :=
  Vary.distances (cells K) corner (position p n)

theorem corner_eq (H : Boundary K n) (p : Config) (hi : i ≤ n) (hj : j ≤ n) :
    cornerDist K n p i j = diskDist K n p (H.vertex hi) (H.vertex hj) := rfl

theorem corner_bound (H : Boundary K n) (p q : Config) (hi : i ≤ n) (hj : j ≤ n) :
    |cornerDist K n p i j - cornerDist K n q i j| ≤ 2*(K.card:ℝ)*maxMove n p q :=
  section_5_1_bound H p q (H.vertex hi) (H.vertex hj)

theorem corner_continuous (H : Boundary K n) (hi : i ≤ n) (hj : j ≤ n) :
    Continuous (fun p => cornerDist K n p i j) :=
  (disk_uniformContinuous H (H.vertex hi) (H.vertex hj)).continuous

theorem objective_continuous (H : Boundary K n) (w : Moments.Table) :
    Continuous (fun p => objective n w (cornerDist K n p)) := by
  unfold objective
  apply continuous_finset_sum
  intro ij h
  obtain ⟨lt,le⟩ := mem_pairs.mp h
  exact continuous_const.mul ((corner_continuous H (lt.le.trans le) le).pow 2)

theorem tiebreak_continuous (H : Boundary K n) (size : 2 ≤ n) :
    Continuous (fun p => (cornerDist K n p 0 2)^2) :=
  (corner_continuous H (Nat.zero_le _) size).pow 2

theorem bounds_closed (H : Boundary K n) (lower cap : Moments.Table) :
    IsClosed {p | Within n lower cap (cornerDist K n p)} := by
  unfold Within
  simp only [Set.setOf_forall]
  refine isClosed_iInter (fun i => isClosed_iInter (fun j => isClosed_iInter (fun lt =>
    isClosed_iInter (fun le => ?_))))
  have h := corner_continuous H (lt.le.trans le) le
  rw [Set.setOf_and,Set.setOf_forall]
  exact (isClosed_le continuous_const h).inter (isClosed_iInter fun _ => isClosed_le h continuous_const)

section Realized
variable [MetricSpace X] {C : Finset X} {v : ℕ → X}
  {T : Triangulation (D ∘ v) n} {E' : X → Plane}

/-- D supplies a single reference triangulation. E and E' can both collapse.
This uses exactly the facewise affine placement relation from Section 5.2. -/
theorem placement_bound (M : Indexed D C F v T) (faces : Triangular D v n F)
    (left : Placement D v n F p E) (right : Placement D v n F q E') (x y : X) :
    |travel F E x y - travel F E' x y| ≤ 2*(F.card:ℝ)*maxMove n p q := by
  obtain ⟨B,both⟩ := coordinates_exist M faces
  have l := (placement_unique M faces p).unique left (both p)
  have r := (placement_unique M faces q).unique right (both q)
  rw [l,r]
  have weights : WeightsOn F B.weights n :=
    fun _ _ z _ => ⟨B.nonneg z,B.unit z⟩
  have conn : Joined F x y := fun U => reachable M.disk.mesh.tree U x y
  exact intrinsic_max weights conn p q

theorem original_bound (M : Indexed D C F v T) (faces : Triangular D v n F)
    (placed : Placement D v n F p E) (x y : X) :
    |dist x y - travel F E x y| ≤ 2*(F.card:ℝ)*maxMove n (D ∘ v) p := by
  have original : Placement D v n F (D ∘ v) D :=
    ⟨fun _ _ => rfl,fun _ _ _ _ _ _ _ _ _ _ eq => eq⟩
  rw [← original_travel M]
  exact placement_bound M faces original placed x y
end Realized

end UltrametricPotentials.Moments.Collapse
