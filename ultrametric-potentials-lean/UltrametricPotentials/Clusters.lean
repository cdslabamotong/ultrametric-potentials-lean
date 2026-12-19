import Comparison
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The finite hierarchy in Section 2 of Draft 2

The labels are the same as in Theorem11.lean. No Euclidean realization is
required. A cluster is a closed ultrametric ball. Its parent is the intersection
of its strict superclusters. We prove this intersection is itself a strict
supercluster for every proper cluster, and identify its actual diameter.
-/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials

open Finset

variable {n : ℕ} {b : Table n} {C E : Finset (Fin n)} {i j k : Fin n}

structure PositiveUltra (b : Table n) : Prop where
  diag : ∀ i, b i i = 0
  pos : ∀ ⦃i j⦄, i ≠ j → 0 < b i j
  symm : ∀ i j, b i j = b j i
  tri : ∀ i j k, b i k ≤ max (b i j) (b j k)

theorem IsBottleneck.toUltra {p : Sites n} (hb : IsBottleneck p b)
    (hp : Function.Injective p) : PositiveUltra b :=
  ⟨hb.diagonal, fun {_ _} h => hb.positive hp h, hb.symmetric, hb.ultrametric⟩

theorem PositiveUltra.nonneg (u : PositiveUltra b) (i j : Fin n) : 0 ≤ b i j := by
  by_cases e : i = j
  · rw [e, u.diag]
  · exact (u.pos e).le

/-- A short change of basepoint preserves the larger distance. -/
theorem PositiveUltra.far (u : PositiveUltra b) (h : b i j < b i k) : b j k = b i k := by
  apply le_antisymm
  · exact (u.tri j i k).trans (max_le ((u.symm j i).le.trans h.le) le_rfl)
  · exact (le_max_iff.mp (u.tri i j k)).resolve_left (not_le.mpr h)

/-- Equivalence class of a label at a nonnegative threshold. -/
def Cluster (b : Table n) (C : Finset (Fin n)) : Prop :=
  ∃ i : Fin n, ∃ t : ℝ, 0 ≤ t ∧ ∀ j, j ∈ C ↔ b i j ≤ t

theorem Cluster.nonempty (h : Cluster b C) (u : PositiveUltra b) : C.Nonempty := by
  obtain ⟨a, _, ht, ha⟩ := h
  exact ⟨a, (ha a).mpr ((u.diag a).le.trans ht)⟩

theorem PositiveUltra.singleton (u : PositiveUltra b) (i : Fin n) : Cluster b {i} := by
  refine ⟨i, 0, le_rfl, fun j => ?_⟩
  rw [mem_singleton]
  exact ⟨fun e => by rw [e, u.diag], fun h => by
    by_contra e
    exact (not_lt_of_ge h) (u.pos (Ne.symm e))⟩

theorem Cluster.recenter (hc : Cluster b C) (u : PositiveUltra b) (hi : i ∈ C) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ j, j ∈ C ↔ b i j ≤ t := by
  obtain ⟨a, t, ht, ha⟩ := hc
  have h := (ha i).mp hi
  refine ⟨t, ht, fun j => ?_⟩
  rw [ha]
  exact ⟨fun d => (u.tri i a j).trans (max_le ((u.symm i a).le.trans h) d),
    fun d => (u.tri a i j).trans (max_le h d)⟩

theorem Cluster.nested (hc : Cluster b C) (he : Cluster b E) (u : PositiveUltra b)
    (hi : i ∈ C) (hi' : i ∈ E) : C ⊆ E ∨ E ⊆ C := by
  obtain ⟨r, _, hr⟩ := hc.recenter u hi
  obtain ⟨s, _, hs⟩ := he.recenter u hi'
  rcases le_total r s with h | h
  · exact Or.inl fun j hj => (hs j).mpr (((hr j).mp hj).trans h)
  · exact Or.inr fun j hj => (hr j).mpr (((hs j).mp hj).trans h)

theorem Cluster.short (hc : Cluster b C) (u : PositiveUltra b)
    (hi : i ∈ C) (hj : j ∈ C) (hk : k ∉ C) : b i j < b i k := by
  obtain ⟨_, _, hr⟩ := hc.recenter u hi
  exact lt_of_le_of_lt ((hr j).mp hj) (lt_of_not_ge (fun h => hk ((hr k).mpr h)))

def distances (b : Table n) (C : Finset (Fin n)) : Set ℝ :=
  {r | ∃ i ∈ C, ∃ j ∈ C, b i j = r}

def height (b : Table n) (C : Finset (Fin n)) : ℝ :=
  sSup (distances b C)

/-- The height is a maximum over actual pairs, even for singletons. -/
theorem height_max (b : Table n) (h : C.Nonempty) :
    IsGreatest (distances b C) (height b C) := by
  obtain ⟨⟨a,d⟩, had, hm⟩ :=
    (C ×ˢ C).exists_max_image (fun ij => b ij.1 ij.2) (h.product h)
  have top : IsGreatest (distances b C) (b a d) := by
    obtain ⟨ha, hd⟩ := mem_product.mp had
    refine ⟨⟨a, ha, d, hd, rfl⟩, ?_⟩
    rintro _ ⟨i, hi, j, hj, rfl⟩
    exact hm (i,j) (mem_product.mpr ⟨hi,hj⟩)
  unfold height
  rw [top.csSup_eq]
  exact top

def parent (b : Table n) (C : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact univ.filter fun i => ∀ E, Cluster b E → C ⊂ E → i ∈ E

def IsParent (b : Table n) (C E : Finset (Fin n)) : Prop :=
  Cluster b E ∧ C ⊂ E ∧ ∀ A, Cluster b A → C ⊂ A → E ⊆ A

def nearest (b : Table n) (i : Fin n) (S : Finset (Fin n)) (hs : S.Nonempty) : ℝ :=
  (S.image (b i)).min' (hs.image (b i))

theorem nearest_mem (b : Table n) (i : Fin n) {S : Finset (Fin n)} (hs : S.Nonempty) :
    ∃ j ∈ S, b i j = nearest b i S hs :=
  mem_image.mp (min'_mem _ (hs.image (b i)))

theorem nearest_le (b : Table n) (i : Fin n) {S : Finset (Fin n)} (hs : S.Nonempty)
    (hj : j ∈ S) : nearest b i S hs ≤ b i j :=
  min'_le _ _ (mem_image_of_mem (b i) hj)

/-- For ANY base label in C, the first distance out of C gives exactly the
radius of the smallest strict supercluster. The witnessing pair attains its
diameter. This allows arbitrarily many children to merge at the same height. -/
theorem Cluster.parent_ball (hc : Cluster b C) (u : PositiveUltra b)
    (ho : Cᶜ.Nonempty) (hi : i ∈ C) :
    IsParent b C (parent b C) ∧
    height b (parent b C) = nearest b i Cᶜ ho := by
  classical
  let r := nearest b i Cᶜ ho
  obtain ⟨a, ha, har⟩ := nearest_mem b i ho
  have ha' := mem_compl.mp ha
  have hr : 0 ≤ r := (u.nonneg i a).trans har.le
  let B := univ.filter (fun j => b i j ≤ r)
  have memB (j : Fin n) : j ∈ B ↔ b i j ≤ r := by simp [B]
  have hb : Cluster b B := ⟨i, r, hr, memB⟩
  have hsub : C ⊆ B := fun j hj => (memB j).mpr ((hc.short u hi hj ha').le.trans har.le)
  have haB : a ∈ B := (memB a).mpr har.le
  have hstrict : C ⊂ B := (ssubset_iff_of_subset hsub).mpr ⟨a, haB, ha'⟩
  have least (E : Finset (Fin n)) (he : Cluster b E) (hs : C ⊂ E) : B ⊆ E := by
    obtain ⟨k, hk, hk'⟩ := exists_of_ssubset hs
    obtain ⟨_, _, ht⟩ := he.recenter u (hs.1 hi)
    have hlow : r ≤ b i k := nearest_le b i ho (mem_compl.mpr hk')
    exact fun j hj => (ht j).mpr (((memB j).mp hj).trans (hlow.trans ((ht k).mp hk)))
  have eq : parent b C = B := by
    ext j
    simp only [parent, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h B hb hstrict, fun h E he hs => least E he hs h⟩
  have top : IsGreatest (distances b B) r := by
    refine ⟨⟨i, hsub hi, a, haB, har⟩, ?_⟩
    rintro _ ⟨j, hj, k, hk, rfl⟩
    exact (u.tri j i k).trans
      (max_le ((u.symm j i).le.trans ((memB j).mp hj)) ((memB k).mp hk))
  rw [eq]
  exact ⟨⟨hb, hstrict, least⟩, top.csSup_eq⟩

theorem Cluster.parent_spec (hc : Cluster b C) (u : PositiveUltra b) (ho : Cᶜ.Nonempty) :
    IsParent b C (parent b C) := by
  obtain ⟨_, hi⟩ := hc.nonempty u
  exact (hc.parent_ball u ho hi).1

theorem Cluster.weight_le (hc : Cluster b C) (u : PositiveUltra b) (ho : Cᶜ.Nonempty)
    (hi : i ∈ C) (hj : j ∉ C) : height b (parent b C) ≤ b i j := by
  rw [(hc.parent_ball u ho hi).2]
  exact nearest_le b i ho (mem_compl.mpr hj)

theorem Cluster.weight_pos (hc : Cluster b C) (u : PositiveUltra b) (ho : Cᶜ.Nonempty) :
    0 < height b (parent b C) := by
  obtain ⟨i, hi⟩ := hc.nonempty u
  obtain ⟨j, hj, e⟩ := nearest_mem b i ho
  rw [(hc.parent_ball u ho hi).2, ← e]
  exact u.pos (fun he => (mem_compl.mp hj) (he ▸ hi))

end UltrametricPotentials
