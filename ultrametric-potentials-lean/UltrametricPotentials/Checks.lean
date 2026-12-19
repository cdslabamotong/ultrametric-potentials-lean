import Theorem11
import Mathlib.Data.Finset.Prod

/-!
# Consequences of the specification
These lemmas test the meaning of the definitions. None assumes Theorem11.
They do not construct the general extension.
-/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials

variable {n : ℕ} {p : Sites n} {b c : Table n} {φ : Coordinates n}

theorem distSq_nonneg (x y : Plane) : 0 ≤ distSq x y :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem distSq_comm (x y : Plane) : distSq x y = distSq y x := by
  unfold distSq
  rw [sub_sq_comm x.1 y.1, sub_sq_comm x.2 y.2]

/-- All feasible squared step bounds, including bounds that are not edge lengths. -/
def feasible (p : Sites n) (i j : Fin n) : Set ℝ :=
  {s | 0 ≤ s ∧ Reach p s i j}

/-- The list of candidate squared thresholds is finite, even though chains
may have arbitrarily many steps. Include diagonal lengths for the empty chain. -/
def levels (p : Sites n) : Finset ℝ :=
  (Finset.univ.product Finset.univ).image
    (fun ij : Fin n × Fin n => distSq (p ij.1) (p ij.2))

theorem step_mem (p : Sites n) (i j : Fin n) : distSq (p i) (p j) ∈ levels p :=
  Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr
    ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩

private theorem feasible_level {i j : Fin n} {s : ℝ} (hs : 0 ≤ s) (path : Reach p s i j) :
    ∃ r ∈ levels p, r ≤ s ∧ r ∈ feasible p i j := by
  induction path with
  | refl =>
    refine ⟨0, ?_, hs, le_rfl, Relation.ReflTransGen.refl⟩
    simpa [distSq] using step_mem p i i
  | @tail u v _ step ih =>
    obtain ⟨r, hr, hrs, hr0, path'⟩ := ih
    let d := distSq (p u) (p v)
    refine ⟨max r d, ?_, max_le hrs step, hr0.trans (le_max_left _ _), ?_⟩
    · rcases max_choice r d with e | e
      · rw [e]; exact hr
      · rw [e]; exact step_mem p u v
    · have hru : Reach p (max r d) i u :=
        Relation.ReflTransGen.mono (fun _ _ hu => le_trans hu (le_max_left _ _)) path'
      exact Relation.ReflTransGen.tail hru (le_max_right r d)

/-- The minimum squared threshold always exists, and is an actual squared
distance between two sites. This proof needs no assumption on the placement. -/
theorem exists_least_level (p : Sites n) (i j : Fin n) :
    ∃ s ∈ levels p, IsLeast (feasible p i j) s := by
  classical
  let good := (levels p).filter (fun s => s ∈ feasible p i j)
  have ne : good.Nonempty := by
    refine ⟨distSq (p i) (p j), Finset.mem_filter.mpr ⟨step_mem p i j, ?_⟩⟩
    exact ⟨distSq_nonneg _ _, Relation.ReflTransGen.single le_rfl⟩
  have hm := Finset.mem_filter.mp (good.min'_mem ne)
  refine ⟨good.min' ne, hm.1, hm.2, ?_⟩
  intro s hs
  obtain ⟨r, hr, hrs, hrpath⟩ := feasible_level hs.1 hs.2
  exact (good.min'_le r (Finset.mem_filter.mpr ⟨hr, hrpath⟩)).trans hrs

/-- The threshold definition is equivalent to an attained minimum for every pair. -/
theorem bottleneck_iff_least :
    IsBottleneck p b ↔ (∀ i j, 0 ≤ b i j) ∧
      ∀ i j, IsLeast (feasible p i j) ((b i j) ^ 2) := by
  constructor
  · intro h
    refine ⟨h.nonneg, ?_⟩
    intro i j
    refine ⟨⟨sq_nonneg _, (h.threshold i j _ (sq_nonneg _)).mp le_rfl⟩, ?_⟩
    intro s hs
    exact (h.threshold i j s hs.1).mpr hs.2
  · rintro ⟨hn, hmin⟩
    refine ⟨hn, ?_⟩
    intro i j s hs
    constructor
    · intro h
      exact Relation.ReflTransGen.mono (fun _ _ a => le_trans a h) (hmin i j).1.2
    · intro path
      exact (hmin i j).2 ⟨hs, path⟩

/-- The only numerical fact needed to turn the finite minimum into an ordinary
length table is existence of nonnegative square roots. This hypothesis is local
to this auxiliary lemma. It is not an assumption of the main proposition. -/
theorem exists_bottleneck_of_roots (p : Sites n)
    (roots : ∀ x : ℝ, 0 ≤ x → ∃ y : ℝ, 0 ≤ y ∧ y ^ 2 = x) :
    ∃ b : Table n, IsBottleneck p b := by
  have entry (i j : Fin n) : ∃ y : ℝ, 0 ≤ y ∧ IsLeast (feasible p i j) (y ^ 2) := by
    obtain ⟨s, _, hs⟩ := exists_least_level p i j
    obtain ⟨y, hy, eq⟩ := roots s hs.1.1
    exact ⟨y, hy, eq.symm ▸ hs⟩
  let b : Table n := fun i j => Classical.choose (entry i j)
  have hb (i j : Fin n) := Classical.choose_spec (entry i j)
  exact ⟨b, bottleneck_iff_least.mpr ⟨fun i j => (hb i j).1, fun i j => (hb i j).2⟩⟩

namespace IsBottleneck

/-- There is a chain at the claimed value, so the threshold is attained. -/
theorem attained (h : IsBottleneck p b) (i j : Fin n) :
    Reach p ((b i j) ^ 2) i j :=
  (h.threshold i j _ (sq_nonneg _)).mp le_rfl

/-- Different witnesses cannot change the distances or cut potentials. -/
theorem unique (h : IsBottleneck p b) (g : IsBottleneck p c) : b = c := by
  funext i j
  apply (sq_eq_sq₀ (h.nonneg i j) (g.nonneg i j)).mp
  exact le_antisymm
    ((h.threshold i j _ (sq_nonneg _)).mpr (g.attained i j))
    ((g.threshold i j _ (sq_nonneg _)).mpr (h.attained i j))

theorem diagonal (h : IsBottleneck p b) (i : Fin n) : b i i = 0 := by
  have hz : (b i i) ^ 2 ≤ 0 :=
    (h.threshold i i 0 le_rfl).mpr Relation.ReflTransGen.refl
  exact sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _))

theorem direct (h : IsBottleneck p b) (i j : Fin n) :
    (b i j) ^ 2 ≤ distSq (p i) (p j) :=
  (h.threshold i j _ (distSq_nonneg _ _)).mpr (Relation.ReflTransGen.single le_rfl)

theorem symmetric (h : IsBottleneck p b) (i j : Fin n) : b i j = b j i := by
  have aux (u v : Fin n) : (b u v) ^ 2 ≤ (b v u) ^ 2 := by
    apply (h.threshold u v _ (sq_nonneg _)).mpr
    have rev : Symmetric (fun a d => distSq (p a) (p d) ≤ (b v u) ^ 2) := by
      intro a d had
      exact (distSq_comm (p d) (p a)).le.trans had
    exact Relation.ReflTransGen.symmetric rev (h.attained v u)
  exact (sq_eq_sq₀ (h.nonneg i j) (h.nonneg j i)).mp (le_antisymm (aux i j) (aux j i))

/-- Concatenating two finite chains gives the strong triangle inequality. -/
theorem ultrametric (h : IsBottleneck p b) (i j k : Fin n) :
    b i k ≤ max (b i j) (b j k) := by
  let r := max (b i j) (b j k)
  have hr : 0 ≤ r := (h.nonneg i j).trans (le_max_left _ _)
  have a : Reach p (r ^ 2) i j :=
    (h.threshold i j _ (sq_nonneg r)).mp
      ((sq_le_sq₀ (h.nonneg i j) hr).mpr (le_max_left _ _))
  have d : Reach p (r ^ 2) j k :=
    (h.threshold j k _ (sq_nonneg r)).mp
      ((sq_le_sq₀ (h.nonneg j k) hr).mpr (le_max_right _ _))
  exact (sq_le_sq₀ (h.nonneg i k) hr).mp
    ((h.threshold i k _ (sq_nonneg r)).mpr (Relation.ReflTransGen.trans a d))

/-- For an injective placement the threshold is positive away from the diagonal. -/
theorem positive (h : IsBottleneck p b) (hi : Function.Injective p)
    {i j : Fin n} (hne : i ≠ j) : 0 < b i j := by
  refine lt_of_le_of_ne (h.nonneg i j) ?_
  intro e
  have path : Reach p 0 i j := by
    have H := h.attained i j
    rw [← e, zero_pow (by decide : (2 : ℕ) ≠ 0)] at H
    exact H
  apply hne
  apply Relation.reflTransGen_minimal (r' := Eq) (fun _ => rfl) (fun {_ _ _} a d => a.trans d) _ path
  intro u v step
  apply hi
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    exact le_antisymm ((le_add_of_nonneg_right (sq_nonneg _)).trans step) (sq_nonneg _)
  · apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    exact le_antisymm ((le_add_of_nonneg_left (sq_nonneg _)).trans step) (sq_nonneg _)

/-- A strict threshold test, with the empty path excluded by distinct endpoints. -/
theorem strict_iff (h : IsBottleneck p b) {i j : Fin n} (hne : i ≠ j) (s : ℝ) :
    (b i j) ^ 2 < s ↔
      Relation.ReflTransGen (fun u v => distSq (p u) (p v) < s) i j := by
  constructor
  · intro ht
    exact Relation.ReflTransGen.mono (fun _ _ step => lt_of_le_of_lt step ht) (h.attained i j)
  · intro path
    have aux : i = j ∨ (b i j) ^ 2 < s := by
      clear hne
      induction path with
      | refl => exact Or.inl rfl
      | @tail u v _ step ih =>
        right
        have last : (b u v) ^ 2 < s := lt_of_le_of_lt (h.direct u v) step
        have prev : (b i u) ^ 2 < s := by
          rcases ih with he | hl
          · rw [he, h.diagonal, zero_pow (by decide : (2 : ℕ) ≠ 0)]
            exact lt_of_le_of_lt (sq_nonneg _) last
          · exact hl
        exact lt_of_le_of_lt
          ((sq_le_sq₀ (h.nonneg i v) ((h.nonneg i u).trans (le_max_left _ _))).mpr
            (h.ultrametric i u v))
          (by rcases max_choice (b i u) (b u v) with e | e
              · rw [e]; exact prev
              · rw [e]; exact last)
    exact aux.resolve_left hne

/-- An eligible edge has no competing chain of strictly shorter steps.
Equal-length alternatives do not exclude it. -/
theorem eligible_iff (h : IsBottleneck p b) {i j : Fin n} (hne : i ≠ j) :
    Eligible p b i j ↔
      ¬ Relation.ReflTransGen
        (fun u v => distSq (p u) (p v) < distSq (p i) (p j)) i j := by
  rw [← h.strict_iff hne, not_lt]
  exact ⟨fun he => he.2.le, fun he => ⟨hne, le_antisymm he (h.direct i j)⟩⟩

end IsBottleneck

/-- The induced scalar really does recover the signed cut value at each site. -/
theorem IsExtension.at_site_potential (h : IsExtension p b φ) (D : Cut n) (i : Fin n) :
    potential b φ D (p i) = signed b D i := by
  unfold potential
  rw [Finset.sum_eq_single i]
  · simp [h.at_site, vertex]
  · intro j _ hji
    simp [h.at_site, vertex, hji]
  · intro hnot
    exact (hnot (Finset.mem_univ i)).elim

private theorem weighted_vertex (w : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    (∑ k, w k * (t * vertex i k)) = t * w i := by
  rw [Finset.sum_eq_single i]
  · simp [vertex, mul_comm]
  · intro j _ hji
    simp [vertex, hji]
  · intro hnot
    exact (hnot (Finset.mem_univ i)).elim

/-- Prescribing the whole vector on an eligible segment gives the correct
affine trace for every signed potential on that same segment. -/
theorem IsExtension.segment_potential (h : IsExtension p b φ) (D : Cut n)
    {i j : Fin n} (he : Eligible p b i j) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    potential b φ D (interpolate (p i) (p j) t) =
      (1 - t) * signed b D i + t * signed b D j := by
  unfold potential
  simp only [h.on_segment i j he t ht hu, mul_add, Finset.sum_add_distrib]
  rw [weighted_vertex (signed b D) i, weighted_vertex (signed b D) j]

/-- Another form of the goal that separates existence of the distance table
from the obligation to produce one common extension for that table. -/
theorem separate_goals :
    Theorem11 ↔
    ∀ (n : ℕ), 2 ≤ n → ∀ p : Sites n, Function.Injective p →
      (∃ b, IsBottleneck p b) ∧
      (∀ b, IsBottleneck p b → ∃ φ, IsExtension p b φ) := by
  constructor
  · intro claim m hm P inj
    obtain ⟨B, hb, f, hf⟩ := claim m hm P inj
    refine ⟨⟨B, hb⟩, ?_⟩
    intro C hc
    rw [hc.unique hb]
    exact ⟨f, hf⟩
  · intro split m hm P inj
    obtain ⟨⟨B, hb⟩, ext⟩ := split m hm P inj
    exact ⟨B, hb, ext B hb⟩

end UltrametricPotentials
