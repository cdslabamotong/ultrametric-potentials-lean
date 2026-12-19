import CutBlocks

/-!
# Proposition 2.1 and Corollary 2.2 of Draft 2

The two real suprema below are both attained maxima. The proofs of attainment
are separate and do not require zero total mass. Zero total mass is essential
in comparing the two sides.
-/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials
open Finset

variable {n : ℕ} {b : Table n} {z g : Weights n} {P : Blocks n}

def cutValues (b : Table n) (z : Weights n) : Set ℝ :=
  Set.range fun D : Cut n => |pairing (signed b D) z|

def cutNorm (b : Table n) (z : Weights n) : ℝ :=
  sSup (cutValues b z)

def partitionValues (b : Table n) (z : Weights n) : Set ℝ :=
  {s | ∃ P, ProperPartition b P ∧ score b z P = s}

def maxScore (b : Table n) (z : Weights n) : ℝ :=
  sSup (partitionValues b z)

theorem cutNorm_max (hn : 2 ≤ n) (b : Table n) (z : Weights n) :
    IsGreatest (cutValues b z) (cutNorm b z) := by
  classical
  letI : Fintype (Cut n) := Fintype.ofInjective (Cut.side (n := n)) (by
    rintro ⟨A, _, _⟩ ⟨B, _, _⟩ e
    change A = B at e
    subst B
    rfl)
  obtain ⟨D⟩ := cut_exists hn
  obtain ⟨D₀, _, hm⟩ := univ.exists_max_image
    (fun E : Cut n => |pairing (signed b E) z|) ⟨D, mem_univ _⟩
  have top : IsGreatest (cutValues b z) |pairing (signed b D₀) z| := by
    refine ⟨⟨D₀, rfl⟩, ?_⟩
    rintro _ ⟨E, rfl⟩
    exact hm E (mem_univ _)
  rw [cutNorm, top.csSup_eq]
  exact top

theorem maxScore_max (hn : 2 ≤ n) (u : PositiveUltra b) (z : Weights n) :
    IsGreatest (partitionValues b z) (maxScore b z) := by
  classical
  let F := univ.filter (ProperPartition b)
  have mem (P : Blocks n) : P ∈ F ↔ ProperPartition b P := by simp [F]
  obtain ⟨P₀, hp, hm⟩ := F.exists_max_image (score b z)
    ⟨singles n, (mem _).mpr (singles_partition hn u)⟩
  have top : IsGreatest (partitionValues b z) (score b z P₀) := by
    refine ⟨⟨P₀, (mem _).mp hp, rfl⟩, ?_⟩
    rintro _ ⟨P, h, rfl⟩
    exact hm P ((mem _).mpr h)
  rw [maxScore, top.csSup_eq]
  exact top

theorem le_cutNorm (hn : 2 ≤ n) (b : Table n) (z : Weights n) (D : Cut n) :
    |pairing (signed b D) z| ≤ cutNorm b z :=
  (cutNorm_max hn b z).2 (show |pairing (signed b D) z| ∈ cutValues b z from ⟨D, rfl⟩)

theorem ProperPartition.le_maxScore (hp : ProperPartition b P)
    (hn : 2 ≤ n) (u : PositiveUltra b) (z : Weights n) :
    score b z P ≤ maxScore b z :=
  (maxScore_max hn u z).2 (show score b z P ∈ partitionValues b z from ⟨P, hp, rfl⟩)

theorem cut_to_partition (hn : 2 ≤ n) (u : PositiveUltra b) (hz : ∑ i, z i = 0) :
    2 * cutNorm b z ≤ maxScore b z := by
  obtain ⟨D, e⟩ := (cutNorm_max hn b z).1
  obtain ⟨P, hp, bound⟩ := compatible_partition_bound hn u (signed_compatible u D) hz
  rw [← e]
  exact bound.trans (hp.le_maxScore hn u z)

theorem partition_to_cut (hn : 2 ≤ n) (u : PositiveUltra b) (hz : ∑ i, z i = 0) :
    maxScore b z ≤ 2 * cutNorm b z := by
  obtain ⟨P, hp, e⟩ := (maxScore_max hn u z).1
  obtain ⟨D, bound⟩ := hp.cut_bound hn u hz
  rw [← e]
  exact bound.trans (mul_le_mul_of_nonneg_left (le_cutNorm hn b z D) (by norm_num))

/-- Proposition 2.1, equation (2.1). The parent weight is the maximum pairwise
distance inside the smallest strict supercluster of each block. -/
theorem cluster_partition_identity (hn : 2 ≤ n) (u : PositiveUltra b)
    (hz : ∑ i, z i = 0) :
    cutNorm b z = (1 / 2 : ℝ) * maxScore b z := by
  have eq := le_antisymm (cut_to_partition hn u hz) (partition_to_cut hn u hz)
  linarith

/-- Specialization to the actual bottleneck table from Section 1. -/
theorem IsBottleneck.cluster_identity {p : Sites n} (hb : IsBottleneck p b)
    (hn : 2 ≤ n) (hp : Function.Injective p) (hz : ∑ i, z i = 0) :
    cutNorm b z = (1 / 2 : ℝ) * maxScore b z :=
  cluster_partition_identity hn (hb.toUltra hp) hz

/-- Corollary 2.2. This includes constant functions with arbitrarily large
absolute value, since those pair to zero. -/
theorem compatible_bound (hn : 2 ≤ n) (u : PositiveUltra b)
    (hg : Compatible b g) (hz : ∑ i, z i = 0) :
    |pairing g z| ≤ cutNorm b z := by
  obtain ⟨P, hp, bound⟩ := compatible_partition_bound hn u hg hz
  have h := bound.trans (hp.le_maxScore hn u z)
  rw [cluster_partition_identity hn u hz]
  linarith

end UltrametricPotentials
