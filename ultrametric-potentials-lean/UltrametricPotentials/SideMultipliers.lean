import CycleLift
/-!
# Multipliers from exact side tests

A test decreasing one squared boundary length has rate minus one on
that side. The corresponding multiplier is minus the energy rate.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Vary
open Finset Perturb
open scoped Classical
variable {n : ℕ} {p u : Config} {σ τ η b : Moments.Table}

def work (p : Config) (n : ℕ) (σ : Moments.Table) (u : Config) :=
  ∑ e ∈ pairs n, σ e.1 e.2 * change p u e.1 e.2

def lowerOne (e : ℕ × ℕ) (i j : ℕ) : ℝ := if (i,j) = e then -1 else 0
def edges (n : ℕ) := (pairs n).filter (fun e => IsSide n e.1 e.2)
def correction (n : ℕ) (τ η : Moments.Table) (i j : ℕ) :=
  τ i j - if i+1=j ∨ i=0 ∧ j=n then η i j else 0

structure Tests (p : Config) (n : ℕ) (b τ : Moments.Table) : Prop where
  fixed : ∀ u, Matches p u n (fun _ _ => 0) → work p n τ u = 0
  decrease : ∀ e ∈ edges n, b e.1 e.2 < lengths p e.1 e.2 →
    ∀ u, Matches p u n (lowerOne e) → 0 ≤ work p n τ u

theorem work_linear (p : Config) (n : ℕ) (σ : Moments.Table) (u v : Config) (c : ℝ) :
    work p n σ (fun i => ((u i).1+c*(v i).1,(u i).2+c*(v i).2)) =
      work p n σ u + c*work p n σ v := by
  unfold work
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [change,ds]; ring

theorem match_edges {m : Moments.Table} (h : Matches p u n m)
    (e : ℕ × ℕ) (he : e ∈ edges n) : change p u e.1 e.2 = m e.1 e.2 := by
  obtain ⟨a,b⟩ := mem_filter.mp he
  obtain ⟨lt,le⟩ := mem_pairs.mp a
  exact h _ _ lt le b

theorem work_split (p : Config) (n : ℕ) (τ η : Moments.Table) (u : Config) :
    work p n (correction n τ η) u =
      work p n τ u - ∑ e ∈ edges n, η e.1 e.2 * change p u e.1 e.2 := by
  unfold work edges
  rw [sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro ij _
  unfold correction IsSide
  split_ifs <;> ring

theorem kill_basis (basis : ℕ × ℕ → Config)
    (lift : ∀ e, Matches p (basis e) n (lowerOne e))
    (fixed : ∀ u, Matches p u n (fun _ _ => 0) → work p n σ u = 0)
    (vanish : ∀ e ∈ edges n, work p n σ (basis e) = 0) (S : Finset (ℕ × ℕ))
    (sub : S ⊆ edges n) (u : Config)
    (rest : ∀ e ∈ edges n, e ∉ S → change p u e.1 e.2 = 0) : work p n σ u = 0 := by
  induction S using Finset.induction_on generalizing u with
  | empty =>
    apply fixed
    intro i j lt le adj
    exact rest (i,j) (mem_filter.mpr ⟨mem_pairs.mpr ⟨lt,le⟩,adj⟩) (by simp)
  | @insert e S ne ih =>
    have he := sub (mem_insert_self _ _)
    let c := change p u e.1 e.2
    let y := basis e
    let z : Config := fun i => ((u i).1+c*(y i).1,(u i).2+c*(y i).2)
    have h : work p n σ z = 0 := by
      refine ih (fun _ m => sub (mem_insert_of_mem m)) z ?_
      intro a ha out
      have id : change p z a.1 a.2 = change p u a.1 a.2 + c*change p y a.1 a.2 := by
        simp only [z,change,ds]; ring
      rw [id,match_edges (lift e) a ha]
      by_cases eq : a = e
      · subst a; simp [lowerOne,c]
      · rw [rest a ha (by simp [eq,out])]
        simp [lowerOne,eq]
    unfold z y at h
    rwa [work_linear,vanish e he,mul_zero,add_zero] at h

theorem multipliers (r : Regular p n) (tests : Tests p n b τ) :
    ∃ η, (∀ u, work p n (correction n τ η) u = 0) ∧
      ∀ e ∈ edges n, b e.1 e.2 < lengths p e.1 e.2 → η e.1 e.2 ≤ 0 := by
  choose basis lift using fun e => r.onto (lowerOne e)
  let η : Moments.Table := fun i j => -work p n τ (basis (i,j))
  refine ⟨η,?_,fun e he lt => neg_nonpos.mpr (tests.decrease e he lt _ (lift e))⟩
  have fixed : ∀ u, Matches p u n (fun _ _ => 0) → work p n (correction n τ η) u = 0 := by
    intro u h
    rw [work_split,tests.fixed u h]
    exact sub_eq_zero.mpr (sum_eq_zero (fun e he => by rw [match_edges h e he,mul_zero])).symm
  have vanish : ∀ e ∈ edges n, work p n (correction n τ η) (basis e) = 0 := by
    intro e he
    rw [work_split,sum_eq_single_of_mem e he]
    · rw [match_edges (lift e) e he]
      simp [lowerOne,η]
    · intro f hf ne
      rw [match_edges (lift e) f hf]
      simp [lowerOne,ne]
  exact fun u => kill_basis basis lift fixed vanish (edges n) (fun _ h => h) u (fun _ he ne => (ne he).elim)

theorem work_eq_variation (symm : ∀ i ≤ n, ∀ j ≤ n, σ i j = σ j i) (p u : Config) :
    work p n σ u = firstVariation p n σ u := by
  let f := fun i j => σ i j * (((p j).1-(p i).1)*((u j).1-(u i).1) +
    ((p j).2-(p i).2)*((u j).2-(u i).2))
  change _ = ∑ i ∈ vertices n, ∑ j ∈ vertices n, f i j
  rw [← fold_pairs n f (by intro i; simp [f])]
  apply sum_congr rfl
  intro e he
  obtain ⟨lt,le⟩ := mem_pairs.mp he
  unfold f change ds
  rw [symm _ le _ (lt.le.trans le)]
  ring

end UltrametricPotentials.Moments.Vary
