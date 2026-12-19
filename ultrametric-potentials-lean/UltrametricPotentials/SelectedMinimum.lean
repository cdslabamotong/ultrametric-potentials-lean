import CompactPresentations

/-!
# Existence of the selected minimizer
Two applications of the extreme value theorem on the normalized family.
The comparison extends to all placements via root normalization.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Present
open Finset Collapse Vary Perturb Topology Filter
open scoped Classical
variable {n l i j k r : ℕ} {K L : Faces} {p q : Config} {b cap w : Moments.Table}

variable {T : Pattern n} {z : Presentation n} {d e : Moments.Table}

/-- Primary objective comparison and secondary selection in case of equal values. -/
def Preferred (n : ℕ) (w d e : Moments.Table) : Prop :=
  objective n w d ≤ objective n w e ∧
    (objective n w e = objective n w d → d 0 2 ^ 2 ≤ e 0 2 ^ 2)

/-- All allowed triangulations and all translations of feasible competitors. -/
def Global (n : ℕ) (b cap w d : Moments.Table) : Prop :=
  ∀ (U : Pattern n) (q : Config), Admissible U b cap q →
    Preferred n w d (cornerDist U.faces n q)

def Winner (b cap w : Moments.Table) (z : Presentation n) : Prop :=
  z ∈ family n b cap ∧ Global n b cap w (table z)

/-- Existence of a lexicographically minimizing point in a nonempty compact set. -/
theorem two_minima {X : Type*} [TopologicalSpace X] {S : Set X}
    (compact : IsCompact S) (ne : S.Nonempty) {f g : X → ℝ}
    (cf : Continuous f) (cg : Continuous g) :
    ∃ z ∈ S, ∀ y ∈ S, f z ≤ f y ∧ (f y = f z → g z ≤ g y) := by
  obtain ⟨x,hx,h⟩ := compact.exists_isMinOn ne cf.continuousOn
  have level := compact.inter_right (isClosed_eq cf (continuous_const (y := f x)))
  obtain ⟨z,⟨hz,eq⟩,best⟩ := level.exists_isMinOn ⟨x,hx,rfl⟩ cg.continuousOn
  change f z = f x at eq
  refine ⟨z,hz,fun y hy => ⟨eq.trans_le (isMinOn_iff.mp h y hy),?_⟩⟩
  intro e
  exact isMinOn_iff.mp best y ⟨hy,e.trans eq⟩

theorem global_of_normalized
    (h : ∀ y ∈ family n b cap, Preferred n w d (table y)) : Global n b cap w d := by
  intro U q feasible
  have z := h (U,normalize n q) ⟨normal_normalize n q,feasible.normalized⟩
  change Preferred n w d (cornerDist U.faces n (normalize n q)) at z
  rwa [corner_normalize] at z

/-- A tie is resolved even for triangles, where Draft 4 only needs the primary minimum. -/
theorem exists_selected (ne : (family n b cap).Nonempty) (w : Moments.Table) :
    ∃ z : Presentation n, Winner b cap w z := by
  have size : 2 ≤ n := ne.choose.1.size
  obtain ⟨z,hz,h⟩ := two_minima (section_5_1_compact n b cap) ne
    (energy_continuous n w) (secondary_continuous size)
  exact ⟨z,hz,global_of_normalized h⟩

theorem exists_from_competitor (h : Admissible T b cap p) (w : Moments.Table) :
    ∃ z : Presentation n, Winner b cap w z :=
  exists_selected ((family_nonempty_iff n b cap).mpr ⟨T,p,h⟩) w

/-- The initial disk supplies the caps. It is itself a competitor. -/
theorem exists_for_input (T : Pattern n) (p : Config) (oriented : Oriented T.faces p)
    (lower : ∀ i j, i < j → j ≤ n → b i j ≤ cornerDist T.faces n p i j) (w : Moments.Table) :
    ∃ z : Presentation n, Winner b (cornerDist T.faces n p) w z :=
  exists_from_competitor (T:=T) (p:=p)
    ⟨oriented,fun i j lt le => ⟨lower i j lt le,fun _ => le_rfl⟩⟩ w

theorem Winner.normal (h : Winner b cap w z) : Normal n z.2 := h.1.1
theorem Winner.feasible (h : Winner b cap w z) : Admissible z.1 b cap z.2 := h.1.2
theorem Winner.bounds (h : Winner b cap w z) : Within n b cap (table z) := h.feasible.2

theorem Winner.compare (h : Winner b cap w z) (feasible : Admissible T b cap p) :
    Preferred n w (table z) (cornerDist T.faces n p) := h.2 T p feasible

theorem Winner.same_pattern (h : Winner b cap w z)
    (positive : StrictFaces z.1.faces z.2) (pres : Preserves n z.2 p)
    (within : Within n b cap (cornerDist z.1.faces n p)) :
    objective n w (table z) ≤ objective n w (cornerDist z.1.faces n p) := by
  refine (h.compare (T:=z.1) (p:=p) ⟨?_,within⟩).1
  intro i j k ij jk m
  have hk : k ≤ n := mem_vertices.mp (z.1.face_bound m (by simp))
  exact (pres i (by omega) j (by omega) k hk (positive _ _ _ ij jk m)).le

end UltrametricPotentials.Moments.Present
