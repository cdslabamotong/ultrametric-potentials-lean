import NewTightSide
/-!
# Draft 7, Section 6.1. The fixed input-side condition matters

The fixed constraints hold along the whole interval, including the limit.
If the tests are imposed on all currently tight sides, the same path is a
counterexample to closedness. This concerns pairs of placements and maps.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Perturb Vary Collapse Present Reduce Realize Finset Filter Topology

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {J : Set (ℕ × ℕ)}
namespace TraceTest
open FlatLimit TwoLabel

def path (h : ℝ) : FieldPair pattern unitLabels := (u h, field)

def movingPairs : Set (FieldPair pattern unitLabels) :=
  {z | z ∈ fieldPairs pattern unitLabels colors (inputCaps input) (tightAt z.1)}

theorem path_continuous : Continuous path := by
  have hu : Continuous u := by
    apply continuous_pi
    intro k
    by_cases h : k = 1
    · simp only [u, h, if_true]
      exact continuous_const
    by_cases h' : k = 2
    · simp only [u, h', h, if_false, if_true]
      exact continuous_const.prodMk continuous_id
    simp only [u, h, h', if_false]
    exact continuous_const
  exact hu.prodMk continuous_const

theorem fixed_valid {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1) :
    path h ∈ fieldPairs pattern unitLabels colors (inputCaps input)
      (inputSides input unitLabels colors) := by
  refine ⟨input_admissible hh, short h, at_corner, ?_⟩
  intro i j s m t ht
  rw [input_tight, Set.mem_singleton_iff, Prod.mk.injEq] at m
  rcases m with ⟨rfl,rfl⟩
  exact first_trace s ht

theorem moving_valid {h : ℝ} (hh : h ∈ Set.Ioc (0:ℝ) 1) : path h ∈ movingPairs := by
  change path h ∈ fieldPairs pattern unitLabels colors (inputCaps input) (tightAt (u h))
  rw [tight_positive hh.1, ← input_tight]
  exact fixed_valid ⟨hh.1.le, hh.2⟩

theorem moving_invalid : path 0 ∉ movingPairs := by
  intro h
  have s : RimSide 2 1 2 := .inl ⟨rfl,le_rfl⟩
  have ht : (1:ℝ)/2 ∈ Set.Icc 0 1 := by constructor <;> norm_num
  have eq := h.2.trace 1 2 s new_tight _ ht
  have e := congrArg (fun v : MassVector unitLabels => v.weights 1) eq
  obtain ⟨a,b⟩ := midpoint s ht
  have bad := a.symm.trans (e.trans b)
  norm_num at bad

theorem moving_not_closed : ¬ IsClosed movingPairs := by
  intro h
  have approach : Tendsto path (𝓝[>] (0:ℝ)) (𝓝 (path 0)) :=
    (path_continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  apply moving_invalid
  apply h.mem_of_tendsto approach
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one)] with t ht
  exact moving_valid ht

theorem fixed_limit :
    path 0 ∈ fieldPairs pattern unitLabels colors (inputCaps input)
      (inputSides input unitLabels colors) ∧
    ¬ StrictFaces pattern.faces (u 0) ∧ path 0 ∉ movingPairs := by
  refine ⟨fixed_valid ⟨le_rfl, zero_le_one⟩, ?_, moving_invalid⟩
  exact fun pos => FlatLimit.flat.2 ⟨FlatLimit.flat.1, pos⟩

end TraceTest
end UltrametricPotentials.Moments.Flip
