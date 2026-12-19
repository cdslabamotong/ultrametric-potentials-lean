import NonnegativeCoefficients

/-!
# Section 6.1. The number of diagonal coordinates

Every candidate already obeys the side caps. Only nonboundary pairs
are needed when sparsifying the convex combination. As elsewhere,
n is the last corner index and the number of occurrences is n+1.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset Filter Topology
open scoped Classical Pointwise

variable {n q i j : ℕ} {D : LabelMetric q} {T : Pattern n}
  {lab : Fin (n+1) → Fin q} {p : Config} {X : Model n}
  {z : Presentation n}

def diagonals (n : ℕ) : Finset (ℕ × ℕ) :=
  (pairs n).filter (fun e => ¬ IsSide n e.1 e.2)

theorem mem_diagonals : (i,j) ∈ diagonals n ↔
    i < j ∧ j ≤ n ∧ ¬ IsSide n i j := by
  rw [diagonals,mem_filter,mem_pairs]
  exact and_assoc

theorem triangle_diagonals : diagonals 2 = ∅ := by
  ext ⟨a,b⟩
  simp only [mem_diagonals, IsSide, not_mem_empty, iff_false]
  omega

/-- Upon adding the last corner, the previous closing side becomes
a diagonal and the new corner has n - 1 incident diagonals. -/
theorem diagonals_succ (hn : 2 ≤ n) :
    diagonals (n+1) = insert (0,n) (diagonals n) ∪
      (Ico 1 n).image (fun i => (i,n+1)) := by
  ext ⟨a,b⟩
  have e : (a,b) ∈ (Ico 1 n).image (fun i => (i,n+1)) ↔
      1 ≤ a ∧ a < n ∧ b = n+1 := by
    simp only [mem_image, mem_Ico, Prod.mk.injEq]
    constructor
    · rintro ⟨_,⟨l,h⟩,rfl,rfl⟩
      exact ⟨l,h,rfl⟩
    rintro ⟨l,h,rfl⟩
    exact ⟨a,⟨l,h⟩,rfl,rfl⟩
  rw [mem_diagonals,mem_union,mem_insert,Prod.mk.injEq,mem_diagonals,e]
  unfold IsSide
  omega

theorem diagonal_card_succ (hn : 2 ≤ n) :
    (diagonals (n+1)).card = (diagonals n).card + n := by
  have dis : Disjoint (insert (0,n) (diagonals n))
      ((Ico 1 n).image (fun i => (i,n+1))) := by
    apply disjoint_left.mpr
    intro e he hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    rw [mem_insert,Prod.mk.injEq,mem_diagonals] at he
    omega
  have off : (0,n) ∉ diagonals n :=
    fun h => (mem_diagonals.mp h).2.2 (.inr ⟨rfl,rfl⟩)
  have inj : Function.Injective (fun i : ℕ => (i,n+1)) :=
    fun _ _ eq => (Prod.mk.inj eq).1
  rw [diagonals_succ hn,card_union_of_disjoint dis,card_insert_of_not_mem off,
    card_image_of_injective _ inj,Nat.card_Ico]
  omega

theorem twice_diagonal_card (hn : 2 ≤ n) :
    2 * (diagonals n).card = (n+1)*(n-2) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => simp [triangle_diagonals]
  | succ k ih =>
    rw [← Nat.add_assoc,diagonal_card_succ (by omega),mul_add,ih,
      show 2+k-2 = k by omega,show 2+k+1-2 = k+1 by omega]
    ring

theorem diagonal_card (hn : 2 ≤ n) : (diagonals n).card = (n+1)*(n-2)/2 := by
  rw [← twice_diagonal_card hn]
  omega

end UltrametricPotentials.Moments.Flip
