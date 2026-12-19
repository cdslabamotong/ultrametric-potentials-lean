import Comparison
/-!
# Connectivity at every distance threshold

An edge of minimum length across a nontrivial cut is eligible, including
any ties. Apply this to the component reached by eligible steps. This
works at each squared threshold and uses no spanning tree theorem.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials
open Relation Finset
open scoped Classical

variable {n : ℕ} {p : Sites n} {b : Table n} {i j k l : Fin n}

theorem Eligible.reverse (h : Eligible p b i j) (hb : IsBottleneck p b) :
    Eligible p b j i :=
  ⟨h.1.symm, by rw [distSq_comm,h.2,hb.symmetric j i]⟩

namespace EligibleGraph

/-- An orientation is used to say which side of a cut is left. -/
def Light (p : Sites n) (P : Fin n → Prop) (i j : Fin n) : Prop :=
  P i ∧ ¬ P j ∧ ∀ u v, P u → ¬ P v → distSq (p i) (p j) ≤ distSq (p u) (p v)

theorem exit_step {α : Type*} {r : α → α → Prop} {a d : α} {P : α → Prop}
    (path : ReflTransGen r a d) (ha : P a) (hd : ¬ P d) :
    ∃ u v, P u ∧ ¬ P v ∧ r u v := by
  induction path with
  | refl => exact (hd ha).elim
  | @tail u v _ step ih =>
    by_cases h : P u
    · exact ⟨u,v,h,hd,step⟩
    exact ih h

theorem exists_light {P : Fin n → Prop} (hi : P i) (hj : ¬ P j) :
    ∃ u v, Light p P u v := by
  let S := (univ.product univ : Finset (Fin n × Fin n)).filter (fun e => P e.1 ∧ ¬ P e.2)
  have mem (u v : Fin n) : (u,v) ∈ S ↔ P u ∧ ¬ P v := by simp [S]
  obtain ⟨⟨u,v⟩,h,m⟩ := exists_min_image S (fun e => distSq (p e.1) (p e.2))
    ⟨(i,j),(mem _ _).mpr ⟨hi,hj⟩⟩
  obtain ⟨hu,hv⟩ := (mem u v).mp h
  exact ⟨u,v,hu,hv,fun k l hk hl => m (k,l) ((mem k l).mpr ⟨hk,hl⟩)⟩

theorem Light.eligible {P : Fin n → Prop} (h : Light p P i j)
    (hb : IsBottleneck p b) : Eligible p b i j := by
  have ne : i ≠ j := fun e => h.2.1 (e ▸ h.1)
  apply (hb.eligible_iff ne).mpr
  intro path
  obtain ⟨u,v,hu,hv,lt⟩ := exit_step path h.1 h.2.1
  exact (not_lt_of_ge (h.2.2 u v hu hv)) lt

/-- The converse uses the component at the strict threshold. -/
theorem light_iff (hb : IsBottleneck p b) :
    (∃ P, Light p P i j) ↔ Eligible p b i j := by
  refine ⟨fun ⟨_,h⟩ => h.eligible hb,?_⟩
  intro e
  let P := ReflTransGen (fun u v => distSq (p u) (p v) < distSq (p i) (p j)) i
  refine ⟨P,.refl,(hb.eligible_iff e.1).mp e,?_⟩
  intro u v hu hv
  exact le_of_not_gt (fun h => hv (ReflTransGen.tail hu h))

/-- Reachability using only eligible edges at squared length at most s. -/
def AtLevel (p : Sites n) (b : Table n) (s : ℝ) : Fin n → Fin n → Prop :=
  ReflTransGen (fun i j => Eligible p b i j ∧ distSq (p i) (p j) ≤ s)

end EligibleGraph

namespace IsBottleneck
open EligibleGraph

theorem eligible_cut (hb : IsBottleneck p b) {P : Fin n → Prop} (hi : P i) (hj : ¬ P j) :
    ∃ u v, Light p P u v ∧ Eligible p b u v := by
  obtain ⟨u,v,h⟩ := exists_light (p:=p) hi hj
  exact ⟨u,v,h,h.eligible hb⟩

/-- Removing all ineligible edges leaves every threshold component intact. -/
theorem reach_iff_eligible (hb : IsBottleneck p b) (s : ℝ) (i j : Fin n) :
    Reach p s i j ↔ AtLevel p b s i j := by
  refine ⟨?_,fun path => ReflTransGen.mono (fun _ _ h => h.2) path⟩
  intro path
  by_contra h
  have start : AtLevel p b s i i := ReflTransGen.refl
  obtain ⟨u,v,hu,hv,step⟩ := exit_step path start h
  obtain ⟨a,d,cut,e⟩ := hb.eligible_cut start h
  exact cut.2.1 (ReflTransGen.tail cut.1 ⟨e,(cut.2.2 u v hu hv).trans step⟩)

theorem eligible_bottleneck (hb : IsBottleneck p b) (i j : Fin n) :
    AtLevel p b (b i j ^ 2) i j :=
  (hb.reach_iff_eligible _ i j).mp (hb.attained i j)

theorem eligible_connected (hb : IsBottleneck p b) (i j : Fin n) :
    ReflTransGen (Eligible p b) i j :=
  ReflTransGen.mono (fun _ _ h => h.1) (hb.eligible_bottleneck i j)

end IsBottleneck
end UltrametricPotentials
