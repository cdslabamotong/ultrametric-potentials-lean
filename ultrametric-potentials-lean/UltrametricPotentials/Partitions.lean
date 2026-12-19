import Clusters

/-!
# Proper cluster partitions and the upper bound

For any nonconstant compatible function g, the maximal clusters on which g
is constant form a partition giving an upper bound on twice the absolute
pairing with z. Applied to cut potentials, this proves one side of (2.1).
-/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials
open Finset

abbrev Blocks (n : ℕ) := Finset (Finset (Fin n))
abbrev Weights (n : ℕ) := Fin n → ℝ

variable {n : ℕ} {b : Table n} {P : Blocks n} {C E : Finset (Fin n)}
  {g z : Weights n} {i j : Fin n}

def ProperPartition (b : Table n) (P : Blocks n) : Prop :=
  (∀ C ∈ P, Cluster b C ∧ Cᶜ.Nonempty) ∧
  ∀ i : Fin n, ∃! C, C ∈ P ∧ i ∈ C

def mass (z : Weights n) (C : Finset (Fin n)) : ℝ := ∑ i ∈ C, z i

def score (b : Table n) (z : Weights n) (P : Blocks n) : ℝ :=
  ∑ C ∈ P, height b (parent b C) * |mass z C|

def pairing (g z : Weights n) : ℝ := ∑ i, g i * z i

theorem ProperPartition.unique (h : ProperPartition b P)
    (hc : C ∈ P) (he : E ∈ P) (hi : i ∈ C) (hi' : i ∈ E) : C = E :=
  (h.2 i).unique ⟨hc, hi⟩ ⟨he, hi'⟩

/-- Regroup a sum by blocks without choosing representatives. -/
theorem ProperPartition.sum_blocks (h : ProperPartition b P) (f : Weights n) :
    (∑ C ∈ P, ∑ i ∈ C, f i) = ∑ i, f i := by
  calc
    _ = ∑ C ∈ P, ∑ i, if i ∈ C then f i else 0 := by
      apply sum_congr rfl
      intro C _
      rw [sum_ite_mem, univ_inter]
    _ = ∑ i, f i := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      obtain ⟨C, ⟨hc, hi⟩, unique⟩ := h.2 i
      rw [sum_eq_single_of_mem C hc, if_pos hi]
      intro A ha hne
      exact if_neg (fun him => hne (unique A ⟨ha, him⟩))

theorem ProperPartition.score_nonneg (h : ProperPartition b P) (u : PositiveUltra b)
    (z : Weights n) : 0 ≤ score b z P :=
  sum_nonneg fun C hc =>
    mul_nonneg (((h.1 C hc).1.weight_pos u (h.1 C hc).2).le) (abs_nonneg _)

def singles (n : ℕ) : Blocks n := univ.image fun i : Fin n => ({i} : Finset (Fin n))

theorem singleton_outside (hn : 2 ≤ n) (i : Fin n) : ({i} : Finset (Fin n))ᶜ.Nonempty := by
  by_contra h
  have e : ({i} : Finset (Fin n)) = univ := eq_univ_of_forall fun j => by
    by_contra hj
    exact h ⟨j, mem_compl.mpr hj⟩
  have he := congrArg Finset.card e
  rw [card_singleton, card_fin] at he
  omega

theorem singles_partition (hn : 2 ≤ n) (u : PositiveUltra b) :
    ProperPartition b (singles n) := by
  constructor
  · intro C hc
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    exact ⟨u.singleton i, singleton_outside hn i⟩
  · intro i
    refine ⟨{i}, ⟨mem_image_of_mem _ (mem_univ i), mem_singleton_self i⟩, ?_⟩
    rintro C ⟨hc, hi⟩
    obtain ⟨j, _, rfl⟩ := mem_image.mp hc
    rw [mem_singleton] at hi
    rw [hi]

def UniformOn (g : Weights n) (C : Finset (Fin n)) : Prop :=
  ∀ i ∈ C, ∀ j ∈ C, g i = g j

def MaxUniform (b : Table n) (g : Weights n) (C : Finset (Fin n)) : Prop :=
  Cluster b C ∧ UniformOn g C ∧
  ∀ E, Cluster b E → UniformOn g E → C ⊆ E → E = C

def uniformBlocks (b : Table n) (g : Weights n) : Blocks n := by
  classical
  exact univ.filter (MaxUniform b g)

theorem mem_uniformBlocks : C ∈ uniformBlocks b g ↔ MaxUniform b g C := by
  classical
  simp [uniformBlocks]

theorem maximal_uniform_exists (u : PositiveUltra b) (g : Weights n) (i : Fin n) :
    ∃ C, MaxUniform b g C ∧ i ∈ C := by
  classical
  let F : Blocks n := univ.filter fun C => Cluster b C ∧ UniformOn g C ∧ i ∈ C
  have mem (C : Finset (Fin n)) : C ∈ F ↔ Cluster b C ∧ UniformOn g C ∧ i ∈ C := by
    simp [F]
  have small : ({i} : Finset (Fin n)) ∈ F := by
    refine (mem _).mpr ⟨u.singleton i, ?_, mem_singleton_self i⟩
    simp [UniformOn]
  obtain ⟨C, hc, hmax⟩ := F.exists_max_image Finset.card ⟨_, small⟩
  obtain ⟨cl, uni, hi⟩ := (mem C).mp hc
  refine ⟨C, ⟨cl, uni, ?_⟩, hi⟩
  intro E he hue hs
  exact (eq_of_subset_of_card_le hs (hmax E ((mem E).mpr ⟨he, hue, hs hi⟩))).symm

/-- Laminarity gives uniqueness. Nonconstancy ensures all blocks are proper. -/
theorem uniform_partition (u : PositiveUltra b) (hg : ∃ i j, g i ≠ g j) :
    ProperPartition b (uniformBlocks b g) := by
  constructor
  · intro C hc
    obtain ⟨cl, uni, _⟩ := mem_uniformBlocks.mp hc
    refine ⟨cl, ?_⟩
    obtain ⟨i, j, hne⟩ := hg
    by_cases hi : i ∈ C
    · exact ⟨j, mem_compl.mpr (fun hj => hne (uni i hi j hj))⟩
    · exact ⟨i, mem_compl.mpr hi⟩
  · intro i
    obtain ⟨C, ⟨cl, uni, mx⟩, hi⟩ := maximal_uniform_exists u g i
    refine ⟨C, ⟨mem_uniformBlocks.mpr ⟨cl, uni, mx⟩, hi⟩, ?_⟩
    rintro E ⟨he, hi'⟩
    obtain ⟨cl', uni', mx'⟩ := mem_uniformBlocks.mp he
    rcases cl.nested cl' u hi hi' with h | h
    · exact mx E cl' uni' h
    · exact (mx' C cl uni h).symm

/-- The compatibility hypothesis of Corollary 2.2. -/
def Compatible (b : Table n) (g : Weights n) : Prop :=
  ∀ i j, g i ≠ g j → 2 * max |g i| |g j| ≤ b i j

theorem MaxUniform.bound (h : MaxUniform b g C) (u : PositiveUltra b)
    (hc : Compatible b g) (ho : Cᶜ.Nonempty) (hi : i ∈ C) :
    2 * |g i| ≤ height b (parent b C) := by
  obtain ⟨cl, _, mx⟩ := h
  obtain ⟨par, strict, _⟩ := cl.parent_spec u ho
  have ex : ∃ j ∈ parent b C, g i ≠ g j := by
    by_contra! all
    have uni : UniformOn g (parent b C) :=
      fun a ha d hd => (all a ha).symm.trans (all d hd)
    exact strict.2 (by rw [mx _ par uni strict.1])
  obtain ⟨j, hj, diff⟩ := ex
  have hd := (height_max b (par.nonempty u)).2
    (show b i j ∈ distances b (parent b C) from ⟨i, strict.1 hi, j, hj, rfl⟩)
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans
    ((hc i j diff).trans hd)

theorem pairing_on_block (hu : UniformOn g C) (hi : i ∈ C) (z : Weights n) :
    (∑ j ∈ C, g j * z j) = g i * mass z C := by
  rw [mass, mul_sum]
  exact sum_congr rfl fun j hj => by rw [hu j hj i hi]

/-- A partition realizing the upper estimate. The constant case is handled
by the zero-sum assumption and the singleton partition. -/
theorem compatible_partition_bound (hn : 2 ≤ n) (u : PositiveUltra b)
    (hc : Compatible b g) (hz : ∑ i, z i = 0) :
    ∃ P, ProperPartition b P ∧ 2 * |pairing g z| ≤ score b z P := by
  by_cases hg : ∃ i j, g i ≠ g j
  · have hp := uniform_partition u hg
    refine ⟨uniformBlocks b g, hp, ?_⟩
    unfold pairing
    rw [← hp.sum_blocks (fun i => g i * z i)]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro C hC
    have hm := mem_uniformBlocks.mp hC
    obtain ⟨i, hi⟩ := hm.1.nonempty u
    rw [pairing_on_block hm.2.1 hi z, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hm.bound u hc (hp.1 C hC).2 hi) (abs_nonneg _)
  · push_neg at hg
    have hp := singles_partition hn u
    refine ⟨singles n, hp, ?_⟩
    let a : Fin n := ⟨0, by omega⟩
    have e : pairing g z = 0 := by
      unfold pairing
      calc
        _ = ∑ i, g a * z i := sum_congr rfl fun i _ => by rw [hg i a]
        _ = 0 := by rw [← mul_sum, hz, mul_zero]
    rw [e, abs_zero, mul_zero]
    exact hp.score_nonneg u z

end UltrametricPotentials
