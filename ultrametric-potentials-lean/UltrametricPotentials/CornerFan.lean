import CyclicStress

/-!
# The ordered fan at a boundary occurrence

List consecutive triangulation spokes. Each split of a rooted interval
peels off exactly its last incident triangle. This lets us reason about
the actual sum over the incident sectors rather than an angle modulo a turn.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments
open Finset
variable {n i j k r : ℕ} {p : ℕ → Plane} {T : Triangulation p n}

def Consecutive (T : Triangulation p n) (i j : ℕ) : Prop :=
  0 < i ∧ i < j ∧ T.edge 0 i ∧ T.edge 0 j ∧
    ∀ b, i < b → b < j → ¬ T.edge 0 b

def fan (T : Triangulation p n) (r : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((vertices r) ×ˢ (vertices r)).filter (fun x => Consecutive T x.1 x.2)

theorem mem_fan : (i,j) ∈ fan T r ↔ j ≤ r ∧ Consecutive T i j := by
  classical
  rw [fan,mem_filter,mem_product,mem_vertices,mem_vertices]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.2.1.le.trans h.1,h.1⟩,h.2⟩⟩

theorem first_fan (T : Triangulation p n) : fan T 1 = ∅ := by
  ext ⟨i,j⟩
  simp [mem_fan]
  intro h; rintro ⟨a,b,_⟩
  omega

theorem Consecutive.unique (a : Consecutive T k r) (b : Consecutive T i r) : i = k := by
  rcases lt_trichotomy i k with lt|eq|gt
  · exact (b.2.2.2.2 k lt a.2.1 a.2.2.1).elim
  · exact eq
  · exact (a.2.2.2.2 i gt b.2.1 b.2.2.1).elim

theorem Consecutive.insert (a : Consecutive T k r) : fan T r = insert (k,r) (fan T k) := by
  ext ⟨i,j⟩
  rw [mem_insert,mem_fan,mem_fan]
  constructor
  · rintro ⟨le,b⟩
    rcases le.eq_or_lt with eq|lt
    · subst j; exact Or.inl (by rw [a.unique b])
    refine Or.inr ⟨?_,b⟩
    by_contra! bad
    exact a.2.2.2.2 j bad lt b.2.2.2.1
  · rintro (eq|⟨le,b⟩)
    · cases eq; exact ⟨le_rfl,a⟩
    exact ⟨le.trans a.2.1.le,b⟩

def total (T : Triangulation p n) (f : ℕ → ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ ij ∈ fan T r, f ij.1 ij.2

theorem Consecutive.total (a : Consecutive T k r) (f : ℕ → ℕ → ℝ) :
    Moments.total T f r = Moments.total T f k + f k r := by
  have ne : (k,r) ∉ fan T k := fun mem => (not_le.mpr a.2.1) (mem_fan.mp mem).1
  rw [Moments.total,Moments.total,a.insert,sum_insert ne,add_comm]

variable {X : Type*} [MetricSpace X] {C : Finset X} {v : ℕ → X}
  {F : Finset (Set X)} {D : X → Plane} {S : Triangulation (D ∘ v) n}

theorem Indexed.last_face (M : Indexed D C F v S) (e : S.edge 0 r) (big : 1 < r) :
    ∃ k, Consecutive S k r ∧ 0 < area (D (v 0)) (D (v k)) (D (v r)) := by
  obtain ⟨k,hk,kr,L,R,face⟩ := S.split e big
  refine ⟨k,⟨hk,kr,L,e,?_⟩,face⟩
  intro b kb br edge
  obtain ⟨W,hw,a,c⟩ := M.edge edge (by omega)
  have h := M.order R W hw ⟨b,kb,br,c⟩ 0 (Nat.zero_le _) a
  omega

theorem Indexed.fan_positive (M : Indexed D C F v S) (a : Consecutive S i j) :
    0 < area (D (v 0)) (D (v i)) (D (v j)) := by
  have big : 1 < j := by have := a.1; have := a.2.1; omega
  obtain ⟨k,b,f⟩ := M.last_face a.2.2.2.1 big
  rw [b.unique a]
  exact f

end UltrametricPotentials.Moments
