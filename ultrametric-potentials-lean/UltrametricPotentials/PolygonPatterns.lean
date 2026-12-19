import FanCollapse

/-!
# Finite incidence patterns for a polygon in cyclic order
A polygonal triangulation is split along the triangle incident to its
base. This definition places no conditions on developed coordinates.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Present
open Finset Collapse Vary Perturb Topology Filter
open scoped Classical
variable {n l i j k r : ℕ} {K L : Faces} {p q : Config} {b cap w : Moments.Table}

/-- The interval with a single edge contributes no triangle. -/
inductive Splits : ℕ → ℕ → Faces → Prop
  | side (i : ℕ) : Splits i (i+1) ∅
  | cut {l k r : ℕ} {A B : Faces} (lk : l < k) (kr : k < r)
      (left : Splits l k A) (right : Splits k r B) :
      Splits l r (insert {l,k,r} (A ∪ B))

theorem Splits.face (h : Splits l r K) {S : Finset ℕ} (m : S ∈ K) :
    ∃ a c d, l ≤ a ∧ a < c ∧ c < d ∧ d ≤ r ∧ S = {a,c,d} := by
  induction h with
  | side => simp at m
  | @cut l k r A B lk kr _ _ hl hr =>
    rcases mem_insert.mp m with e|e
    · exact ⟨l,k,r,le_rfl,lk,kr,le_rfl,e⟩
    rcases mem_union.mp e with v|v
    · obtain ⟨a,c,d,u,i,j,t,z⟩ := hl v
      exact ⟨a,c,d,u,i,j,t.trans kr.le,z⟩
    obtain ⟨a,c,d,u,i,j,t,z⟩ := hr v
    exact ⟨a,c,d,lk.le.trans u,i,j,t,z⟩

theorem Splits.indices (h : Splits l r K) {S : Finset ℕ} (m : S ∈ K) {a : ℕ} (ha : a ∈ S) :
    l ≤ a ∧ a ≤ r := by
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := h.face m
  simp only [mem_insert,mem_singleton] at ha
  omega

theorem Splits.base (h : Splits l r K) (size : l+1 < r) :
    ∃ A ∈ K, l ∈ A ∧ r ∈ A := by
  cases h with
  | side => omega
  | @cut l k r A B _ _ _ _ =>
    exact ⟨{l,k,r},mem_insert_self _ _,by simp,by simp⟩

theorem Splits.chain (h : Splits l r K) (size : l+1 < r) (lo : l ≤ i) (hi : i < r) :
    ∃ A ∈ K, i ∈ A ∧ i+1 ∈ A := by
  induction h with
  | side => omega
  | @cut l k r A B lk kr _ _ hl hr =>
    by_cases left : i < k
    · by_cases large : l+1 < k
      · obtain ⟨W,hw,u,v⟩ := hl large lo left
        exact ⟨W,mem_insert_of_mem (mem_union_left _ hw),u,v⟩
      exact ⟨{l,k,r},mem_insert_self _ _,by simp; omega,by simp; omega⟩
    by_cases large : k+1 < r
    · obtain ⟨W,hw,u,v⟩ := hr large (by omega) hi
      exact ⟨W,mem_insert_of_mem (mem_union_right _ hw),u,v⟩
    exact ⟨{l,k,r},mem_insert_self _ _,by simp; omega,by simp; omega⟩

/-- Only the incidence pattern is recorded. The last vertex has index n. -/
structure Pattern (n : ℕ) where
  faces : Faces
  size : 2 ≤ n
  split : Splits 0 n faces

namespace Pattern
variable (T : Pattern n)

theorem boundary : Collapse.Boundary T.faces n := by
  have h := T.size
  refine ⟨by omega,?_,?_⟩
  · intro A ha i hi
    exact mem_vertices.mpr (T.split.indices ha hi).2
  intro i hi
  exact T.split.chain h (Nat.zero_le _) hi

theorem face_bound {A : Finset ℕ} (ha : A ∈ T.faces) : A ⊆ vertices n :=
  T.boundary.bound A ha

theorem in_catalog : T.faces ∈ (vertices n).powerset.powerset := by
  apply mem_powerset.mpr
  intro S h
  exact mem_powerset.mpr (T.face_bound h)

theorem ext_faces {T U : Pattern n} (eq : T.faces = U.faces) : T = U := by
  cases T; cases U
  congr

instance finite (n : ℕ) : Finite (Pattern n) :=
  Finite.of_injective (fun T : Pattern n =>
    (⟨T.faces,T.in_catalog⟩ : ↥(vertices n).powerset.powerset))
      (fun _ _ h => ext_faces (congrArg Subtype.val h))

instance topology (n : ℕ) : TopologicalSpace (Pattern n) := ⊥
instance discrete (n : ℕ) : DiscreteTopology (Pattern n) := ⟨rfl⟩

end Pattern

theorem finite_triangulations (n : ℕ) : {K : Faces | 2 ≤ n ∧ Splits 0 n K}.Finite := by
  apply (vertices n).powerset.powerset.finite_toSet.subset
  intro K h
  exact (Pattern.mk K h.1 h.2).in_catalog

end UltrametricPotentials.Moments.Present
