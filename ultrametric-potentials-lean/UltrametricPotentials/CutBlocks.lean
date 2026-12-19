import Partitions

/-!
# Cut potentials on clusters

All results here use the signed cut potential from Theorem11.lean. For the
lower inequality we assign every block its mass sign. Monochromatic blocks
may merge. They already have a constant potential of magnitude at least
half their old parent height, so no explicit merge algorithm is needed.
-/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials
open Finset

variable {n : ℕ} {b : Table n} {P : Blocks n} {C S : Finset (Fin n)}
  {D : Cut n} {z : Weights n} {i j : Fin n}

theorem nearest_nonneg (u : PositiveUltra b) (i : Fin n) (hs : S.Nonempty) :
    0 ≤ nearest b i S hs := by
  obtain ⟨k, _, e⟩ := nearest_mem b i hs
  rw [← e]
  exact u.nonneg _ _

theorem nearest_eq (u : PositiveUltra b) (hs : S.Nonempty)
    (h : ∀ k ∈ S, b i j < b i k) : nearest b j S hs = nearest b i S hs := by
  obtain ⟨k, hk, ek⟩ := nearest_mem b i hs
  obtain ⟨l, hl, el⟩ := nearest_mem b j hs
  apply le_antisymm
  · rw [← ek, ← u.far (h k hk)]
    exact nearest_le b j hs hk
  · rw [← el, u.far (h l hl)]
    exact nearest_le b i hs hl

theorem signed_in (b : Table n) (hi : i ∈ D.side) :
    signed b D i = nearest b i D.sideᶜ D.outside / 2 := by
  unfold signed
  rw [if_pos hi]
  rfl

theorem signed_out (b : Table n) (hi : i ∉ D.side) :
    signed b D i = -nearest b i D.side D.inside / 2 := by
  unfold signed
  rw [if_neg hi]
  rfl

/-- If a second label is closer than the first opposite label, then it has
the same side and the same first opposite distance. -/
theorem signed_close (u : PositiveUltra b) (h : b i j < 2 * |signed b D i|) :
    signed b D i = signed b D j := by
  by_cases hi : i ∈ D.side
  · rw [signed_in b hi, abs_of_nonneg
      (div_nonneg (nearest_nonneg u i D.outside) (by norm_num))] at h
    have r : b i j < nearest b i D.sideᶜ D.outside := by linarith
    have hj : j ∈ D.side := by
      by_contra hj
      exact not_le.mpr r (nearest_le b i D.outside (mem_compl.mpr hj))
    have e := nearest_eq u D.outside
      (fun k hk => r.trans_le (nearest_le b i D.outside hk))
    rw [signed_in b hi, signed_in b hj, e]
  · rw [signed_out b hi, neg_div, abs_neg, abs_of_nonneg
      (div_nonneg (nearest_nonneg u i D.inside) (by norm_num))] at h
    have r : b i j < nearest b i D.side D.inside := by linarith
    have hj : j ∉ D.side := fun hj => not_le.mpr r (nearest_le b i D.inside hj)
    have e := nearest_eq u D.inside
      (fun k hk => r.trans_le (nearest_le b i D.inside hk))
    rw [signed_out b hi, signed_out b hj, e]

theorem signed_compatible (u : PositiveUltra b) (D : Cut n) :
    Compatible b (signed b D) := by
  intro i j h
  rcases max_choice |signed b D i| |signed b D j| with e | e
  · rw [e]
    exact le_of_not_gt (fun bad => h (signed_close u bad))
  · rw [e, u.symm i j]
    exact le_of_not_gt (fun bad => h.symm (signed_close u bad))

/-- Uniform cut membership on a cluster forces uniform signed potential. -/
theorem Cluster.uniform_signed (cl : Cluster b C) (u : PositiveUltra b)
    (same : ∀ i ∈ C, ∀ j ∈ C, i ∈ D.side ↔ j ∈ D.side) :
    UniformOn (signed b D) C := by
  intro i hi j hj
  by_cases ha : i ∈ D.side
  · have outside (k : Fin n) (hk : k ∈ D.sideᶜ) : k ∉ C :=
      fun h => (mem_compl.mp hk) ((same i hi k h).mp ha)
    have e := nearest_eq u D.outside (fun k hk => cl.short u hi hj (outside k hk))
    rw [signed_in b ha, signed_in b ((same i hi j hj).mp ha), e]
  · have outside (k : Fin n) (hk : k ∈ D.side) : k ∉ C :=
      fun h => ha ((same i hi k h).mpr hk)
    have e := nearest_eq u D.inside (fun k hk => cl.short u hi hj (outside k hk))
    rw [signed_out b ha, signed_out b (mt (same i hi j hj).mpr ha), e]

/-- If the side agrees with the sign of the mass, the contribution to
twice the pairing pays at least the full weighted absolute block mass. -/
theorem Cluster.signed_lower (cl : Cluster b C) (u : PositiveUltra b) (ho : Cᶜ.Nonempty)
    (agree : ∀ i ∈ C, i ∈ D.side ↔ 0 ≤ mass z C) :
    height b (parent b C) * |mass z C| ≤ 2 * ∑ i ∈ C, signed b D i * z i := by
  obtain ⟨i, hi⟩ := cl.nonempty u
  have hu := cl.uniform_signed (D := D) u
    (fun a ha d hd => (agree a ha).trans (agree d hd).symm)
  rw [pairing_on_block hu hi z, ← mul_assoc]
  by_cases hs : 0 ≤ mass z C
  · obtain ⟨j, hj, e⟩ := nearest_mem b i D.outside
    have hj' : j ∉ C := fun hj' => (mem_compl.mp hj) ((agree j hj').mpr hs)
    have bound := cl.weight_le u ho hi hj'
    rw [abs_of_nonneg hs, signed_in b ((agree i hi).mpr hs), ← e]
    exact mul_le_mul_of_nonneg_right (by linarith) hs
  · obtain ⟨j, hj, e⟩ := nearest_mem b i D.inside
    have hj' : j ∉ C := fun hj' => hs ((agree j hj').mp hj)
    have bound := cl.weight_le u ho hi hj'
    rw [signed_out b (mt (agree i hi).mp hs), ← e]
    calc
      _ ≤ b i j * |mass z C| := mul_le_mul_of_nonneg_right bound (abs_nonneg _)
      _ = _ := by rw [abs_of_neg (lt_of_not_ge hs)]; ring

/-- Nonzero block masses sum to zero, so the chosen side and its complement
are both inhabited. Zero-mass blocks are placed on the nonnegative side. -/
theorem ProperPartition.sign_cut (h : ProperPartition b P) (u : PositiveUltra b)
    (hz : ∑ i, z i = 0) (hne : ¬ ∀ C ∈ P, mass z C = 0) :
    ∃ D : Cut n, ∀ C ∈ P, ∀ i ∈ C, i ∈ D.side ↔ 0 ≤ mass z C := by
  classical
  have total : ∑ C ∈ P, mass z C = 0 := (h.sum_blocks z).trans hz
  have pos : ∃ C ∈ P, 0 < mass z C := by
    by_contra! he
    exact hne ((sum_eq_zero_iff_of_nonpos he).mp total)
  have neg : ∃ C ∈ P, mass z C < 0 := by
    by_contra! he
    exact hne ((sum_eq_zero_iff_of_nonneg he).mp total)
  let A : Finset (Fin n) := univ.filter (fun i => ∃ C ∈ P, i ∈ C ∧ 0 ≤ mass z C)
  have mem (C : Finset (Fin n)) (hc : C ∈ P) (i : Fin n) (hi : i ∈ C) :
      i ∈ A ↔ 0 ≤ mass z C := by
    simp only [A, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨E, he, hi', hm⟩
      rwa [h.unique hc he hi hi']
    · exact fun hm => ⟨C, hc, hi, hm⟩
  obtain ⟨C, hc, hp⟩ := pos
  obtain ⟨E, he, hm⟩ := neg
  obtain ⟨i, hi⟩ := (h.1 _ hc).1.nonempty u
  obtain ⟨j, hj⟩ := (h.1 _ he).1.nonempty u
  exact ⟨⟨A, ⟨i, (mem C hc i hi).mpr hp.le⟩,
    ⟨j, mem_compl.mpr (fun hj' => not_le.mpr hm ((mem E he j hj).mp hj'))⟩⟩, mem⟩

theorem cut_exists (hn : 2 ≤ n) : Nonempty (Cut n) := by
  let i : Fin n := ⟨0, by omega⟩
  exact ⟨⟨{i}, singleton_nonempty i, singleton_outside hn i⟩⟩

/-- Reverse bound for every partition, including the all-zero case. -/
theorem ProperPartition.cut_bound (h : ProperPartition b P) (hn : 2 ≤ n)
    (u : PositiveUltra b) (hz : ∑ i, z i = 0) :
    ∃ D : Cut n, score b z P ≤ 2 * |pairing (signed b D) z| := by
  by_cases he : ∀ C ∈ P, mass z C = 0
  · obtain ⟨D⟩ := cut_exists hn
    have e : score b z P = 0 := sum_eq_zero fun C hc => by rw [he C hc, abs_zero, mul_zero]
    refine ⟨D, ?_⟩
    rw [e]
    exact mul_nonneg (by norm_num) (abs_nonneg _)
  obtain ⟨D, hd⟩ := h.sign_cut u hz he
  refine ⟨D, ?_⟩
  calc
    _ ≤ 2 * pairing (signed b D) z := by
      unfold pairing
      rw [← h.sum_blocks (fun i => signed b D i * z i), mul_sum]
      exact sum_le_sum fun C hc => (h.1 C hc).1.signed_lower u (h.1 C hc).2 (hd C hc)
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)

end UltrametricPotentials
