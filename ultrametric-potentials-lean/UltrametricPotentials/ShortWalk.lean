import CellWalk

/-!
# Compressing walks in a fixed family of cells

A cell is specified before development. Incidence does not change when
a triangle becomes a segment or a point. No metric on X is needed.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Collapse
open Finset Perturb Vary Filter Topology
open scoped Classical
variable {X : Type*} {F : Finset (Set X)} {D E : X → Plane} {a b c : X}
  {k n i j : ℕ} {s t ε : ℝ} {p q : Config}

/-- A walk with explicitly counted steps. -/
inductive Steps (F : Finset (Set X)) (D : X → Plane) (a : X) : X → ℕ → ℝ → Prop
  | start : Steps F D a a 0 0
  | step {x y : X} {l : ℝ} {k : ℕ} {W : Set X} : Steps F D a x k l →
      W ∈ F → x ∈ W → y ∈ W → Steps F D a y (k+1) (l + length (D x) (D y))

theorem Steps.path (w : Steps F D a b k s) : Vary.Path F D a b s := by
  induction w with
  | start => exact .start
  | step _ m x y ih => exact ih.step m x y

def Budget (F : Finset (Set X)) (D : X → Plane) (a b : X) (n : ℕ) (s : ℝ) :=
  ∃ k ≤ n, ∃ t ≤ s, Steps F D a b k t

theorem Budget.weaken (h : Budget F D a b k s) (kn : k ≤ n) (st : s ≤ t) :
    Budget F D a b n t := by
  obtain ⟨j,hj,u,hu,w⟩ := h
  exact ⟨j,hj.trans kn,u,hu.trans st,w⟩

theorem Budget.step (h : Budget F D a b k s) {W : Set X} (hw : W ∈ F) (x : b ∈ W)
    (y : c ∈ W) : Budget F D a c (k+1) (s+length (D b) (D c)) := by
  obtain ⟨j,hj,u,hu,w⟩ := h
  exact ⟨_,Nat.succ_le_succ hj,_,add_le_add hu le_rfl,w.step hw x y⟩

/-- Keep shortcuts to every point of every face already visited.
This stronger induction statement absorbs later returns to the same face. -/
theorem shortcuts (w : Vary.Path F D a b s) :
    ∃ S : Finset (Set X), S ⊆ F ∧ Budget F D a b S.card s ∧
      ∀ W ∈ S, ∀ z ∈ W, Budget F D a z S.card (s + length (D b) (D z)) := by
  induction w with
  | start => exact ⟨∅,empty_subset _,⟨0,le_rfl,0,le_rfl,.start⟩,by simp⟩
  | @step x y l W _ hw hx hy ih =>
    obtain ⟨S,sub,old,seen⟩ := ih
    have keep (V) (hv : V ∈ S) (z) (hz : z ∈ V) :
        Budget F D a z S.card (l + length (D x) (D y) + length (D y) (D z)) := by
      apply (seen V hv z hz).weaken le_rfl
      rw [add_assoc]; exact add_le_add le_rfl (triangle_length _ _ _)
    by_cases used : W ∈ S
    · exact ⟨S,sub,seen W used y hy,keep⟩
    refine ⟨insert W S,insert_subset hw sub,?_,?_⟩
    · rw [card_insert_of_not_mem used]
      exact old.step hw hx hy
    intro V hv z hz
    rw [card_insert_of_not_mem used]
    rcases mem_insert.mp hv with rfl|m
    · apply (old.step hw hx hz).weaken le_rfl
      rw [add_assoc]; exact add_le_add le_rfl (triangle_length _ _ _)
    exact (keep V m z hz).weaken (Nat.le_succ _) le_rfl

/-- The step bound from Draft 4, Section 5.1, also for zero-cost steps. -/
theorem compress (w : Vary.Path F D a b s) : ∃ k ≤ F.card, ∃ t ≤ s, Steps F D a b k t := by
  obtain ⟨S,sub,h,_⟩ := shortcuts w
  exact h.weaken (card_le_card sub) le_rfl

/-- Pure incidence, independent of both placements. -/
def Joined (F : Finset (Set X)) (a b : X) :=
  ∀ D : X → Plane, ∃ s, Vary.Path F D a b s

theorem Joined.refl (F : Finset (Set X)) (a : X) : Joined F a a :=
  fun _ => ⟨0,.start⟩

theorem Joined.cell {W : Set X} (hw : W ∈ F) (x : a ∈ W) (y : b ∈ W) : Joined F a b :=
  fun D => ⟨_,oneStep D hw x y⟩

theorem Joined.trans (h : Joined F a b) (g : Joined F b c) : Joined F a c := by
  intro D
  obtain ⟨_,l⟩ := h D
  obtain ⟨_,r⟩ := g D
  exact ⟨_,l.append r⟩

theorem reverse_path (w : Vary.Path F D a b s) : Vary.Path F D b a s := by
  induction w with
  | start => exact .start
  | step _ hw x y ih =>
    rw [add_comm,length_symmetric]
    exact (oneStep D hw y x).append ih

theorem Joined.symm (h : Joined F a b) : Joined F b a := by
  intro D
  obtain ⟨s,w⟩ := h D
  exact ⟨s,reverse_path w⟩

theorem joined_of_path (w : Vary.Path F D a b s) : Joined F a b := by
  induction w with
  | start => exact .refl _ _
  | step _ hw x y ih => exact ih.trans (.cell hw x y)

end UltrametricPotentials.Moments.Collapse
