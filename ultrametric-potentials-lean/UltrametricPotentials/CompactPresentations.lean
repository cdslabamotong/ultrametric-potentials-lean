import BoundaryBounds

/-!
# Compactness in Section 5.1 of Draft 4
The pattern coordinate is discrete. Weak inequalities retain zero-area
faces, and coordinates past the last vertex are set equal to zero.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Present
open Finset Collapse Vary Perturb Topology Filter
open scoped Classical
variable {n l i j k r : ℕ} {K L : Faces} {p q : Config} {b cap w : Moments.Table}


theorem area_continuous (i j k : ℕ) :
    Continuous (fun p : Config => area (p i) (p j) (p k)) := by
  have a : Continuous (fun p : Config => p i) := continuous_apply i
  have c : Continuous (fun p : Config => p j) := continuous_apply j
  have d : Continuous (fun p : Config => p k) := continuous_apply k
  exact ((c.fst.sub a.fst).mul (d.snd.sub a.snd)).sub
    ((c.snd.sub a.snd).mul (d.fst.sub a.fst))

theorem orientations_closed (K : Faces) : IsClosed {p | Oriented K p} := by
  unfold Oriented
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (area_continuous i j k)

theorem normal_closed (n : ℕ) : IsClosed {p | Normal n p} := by
  unfold Normal
  rw [Set.setOf_and]
  refine (isClosed_eq (continuous_apply 0) continuous_const).inter ?_
  simp only [Set.setOf_forall]
  exact isClosed_iInter (fun i => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply i) continuous_const)

theorem admissible_closed (T : Pattern n) (b cap : Moments.Table) :
    IsClosed {p | Admissible T b cap p} :=
  (orientations_closed T.faces).inter (bounds_closed T.boundary b cap)

def slice (T : Pattern n) (b cap : Moments.Table) : Set Config :=
  {p | Normal n p ∧ Admissible T b cap p}

theorem fixed_compact (T : Pattern n) (b cap : Moments.Table) :
    IsCompact (slice T b cap) := by
  have box : IsCompact {p : Config | ∀ i, p i ∈ Metric.closedBall (0 : Plane) (radius n cap)} :=
    isCompact_pi_infinite (fun i => isCompact_closedBall _ _)
  exact box.of_isClosed_subset ((normal_closed n).inter (admissible_closed T b cap))
    fun _ h => all_bounded h.2 h.1

abbrev Presentation (n : ℕ) := Pattern n × Config

/-- The normalized family, including all triangulations, with the same fixed caps. -/
def family (n : ℕ) (b cap : Moments.Table) : Set (Presentation n) :=
  {z | z.2 ∈ slice z.1 b cap}

theorem family_eq (n : ℕ) (b cap : Moments.Table) :
    family n b cap = ⋃ T : Pattern n, (fun p => (T,p)) '' (slice T b cap) := by
  ext z
  constructor
  · intro h
    exact Set.mem_iUnion.mpr ⟨z.1,z.2,h,rfl⟩
  intro h
  obtain ⟨T,p,hp,rfl⟩ := Set.mem_iUnion.mp h
  exact hp

/-- Task B. No assumption of nonemptiness, positive areas, or positive bounds. -/
theorem section_5_1_compact (n : ℕ) (b cap : Moments.Table) :
    IsCompact (family n b cap) := by
  rw [family_eq]
  exact isCompact_iUnion fun T =>
    (fixed_compact T b cap).image (continuous_const.prodMk continuous_id)

theorem family_nonempty_iff (n : ℕ) (b cap : Moments.Table) :
    (family n b cap).Nonempty ↔ ∃ T : Pattern n, ∃ p, Admissible T b cap p := by
  constructor
  · rintro ⟨⟨T,p⟩,h⟩
    exact ⟨T,p,h.2⟩
  rintro ⟨T,p,h⟩
  exact ⟨(T,normalize n p),normal_normalize _ _,h.normalized⟩

/-- The distance table on corner occurrences. -/
def table (z : Presentation n) := cornerDist z.1.faces n z.2

theorem entry_continuous (hi : i ≤ n) (hj : j ≤ n) :
    Continuous (fun z : Presentation n => table z i j) :=
  continuous_prod_of_discrete_left.mpr fun T => corner_continuous T.boundary hi hj

theorem energy_continuous (n : ℕ) (w : Moments.Table) :
    Continuous (fun z : Presentation n => objective n w (table z)) :=
  continuous_prod_of_discrete_left.mpr fun T => objective_continuous T.boundary w

theorem secondary_continuous (size : 2 ≤ n) :
    Continuous (fun z : Presentation n => table z 0 2 ^ 2) := by
  exact (entry_continuous (Nat.zero_le n) size).pow 2

end UltrametricPotentials.Moments.Present
