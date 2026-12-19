import NormConsequences

/-!
# Standalone statement of the two maxima in Proposition 2.1

This is also a check of the indexing sets, signs, and normalization. In the
second maximum the proper-cluster and exact-cover conditions are expanded.
The result specifies both maxima as attained, with a factor two between them.
-/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials
open Finset

theorem equation_2_1 {n : ℕ} (hn : 2 ≤ n) (b : Table n)
    (u : PositiveUltra b) (z : Fin n → ℝ) (hz : ∑ i, z i = 0) :
    ∃ t : ℝ,
      IsGreatest (Set.range fun D : Cut n => |∑ i, signed b D i * z i|) t ∧
      IsGreatest {s : ℝ | ∃ P : Finset (Finset (Fin n)),
        ((∀ C ∈ P, (∃ a : Fin n, ∃ r : ℝ, 0 ≤ r ∧ ∀ i, i ∈ C ↔ b a i ≤ r)
                     ∧ Cᶜ.Nonempty) ∧
         (∀ i : Fin n, ∃! C, C ∈ P ∧ i ∈ C)) ∧
        (∑ C ∈ P, height b (parent b C) * |∑ i ∈ C, z i|) = s} (2 * t) := by
  refine ⟨cutNorm b z, cutNorm_max hn b z, ?_⟩
  change IsGreatest (partitionValues b z) (2 * cutNorm b z)
  have eq : 2 * cutNorm b z = maxScore b z := by
    linarith [cluster_partition_identity hn u hz]
  rw [eq]
  exact maxScore_max hn u z

end UltrametricPotentials
