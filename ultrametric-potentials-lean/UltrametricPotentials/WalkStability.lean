import ShortWalk

/-!
# Stability of the infimum of walk lengths

Estimate both infima on the same abstract set, before identifying
points of zero distance. No existence of a shortest path is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Collapse
open Finset Perturb Vary Filter Topology
open scoped Classical
variable {X : Type*} {F : Finset (Set X)} {D E : X → Plane} {a b c : X}
  {k n i j : ℕ} {s t ε : ℝ} {p q : Config}

/-- The displacement bound is only needed on the union of the cells. -/
def Moves (F : Finset (Set X)) (D E : X → Plane) (ε : ℝ) :=
  ∀ W ∈ F, ∀ x ∈ W, length (D x) (E x) ≤ ε

theorem Moves.symm (h : Moves F D E ε) : Moves F E D ε := by
  intro W hw x hx
  rw [length_symmetric]
  exact h W hw x hx

theorem Moves.step (h : Moves F D E ε) {W : Set X} (hw : W ∈ F) (x : a ∈ W) (y : b ∈ W) :
    length (E a) (E b) ≤ length (D a) (D b) + 2*ε := by
  have l := h W hw a x
  rw [length_symmetric] at l
  linarith only [l,h W hw b y,triangle_length (E a) (D a) (E b),
    triangle_length (D a) (D b) (E b)]

theorem Steps.transport (w : Steps F D a b k s) (h : Moves F D E ε) :
    ∃ t, Steps F E a b k t ∧ t ≤ s + 2*(k:ℝ)*ε := by
  induction w with
  | start => exact ⟨0,.start,by simp⟩
  | step _ hw hx hy ih =>
    obtain ⟨t,p,le⟩ := ih
    refine ⟨_,p.step hw hx hy,?_⟩
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [le,h.step hw hx hy]

theorem travel_one_way (h : Moves F D E ε) (pos : 0 ≤ ε) (conn : Joined F a b) :
    travel F E a b - 2*(F.card:ℝ)*ε ≤ travel F D a b := by
  apply le_csInf (show {s | Vary.Path F D a b s}.Nonempty from conn D)
  intro s w
  obtain ⟨k,hk,t,ht,short⟩ := compress w
  obtain ⟨u,z,bound⟩ := short.transport h
  have hk' : (k:ℝ) ≤ F.card := by exact_mod_cast hk
  have cost := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk' (by norm_num : (0:ℝ) ≤ 2)) pos
  linarith only [z.path.bound,bound,ht,cost]

theorem travel_stability (h : Moves F D E ε) (pos : 0 ≤ ε) (conn : Joined F a b) :
    |travel F D a b - travel F E a b| ≤ 2*(F.card:ℝ)*ε := by
  rw [abs_le]
  constructor
  · linarith only [travel_one_way h pos conn]
  · linarith only [travel_one_way h.symm pos conn]

theorem travel_nonneg (conn : Joined F a b) (D : X → Plane) : 0 ≤ travel F D a b :=
  le_csInf (show {s | Vary.Path F D a b s}.Nonempty from conn D)
    fun _ w => (Real.sqrt_nonneg _).trans (Vary.Path.lower w)

theorem travel_self (F : Finset (Set X)) (D : X → Plane) (a : X) : travel F D a a = 0 :=
  le_antisymm (Vary.Path.start (F:=F) (a:=a) (E:=D)).bound (travel_nonneg (.refl F a) D)

theorem travel_symm (F : Finset (Set X)) (D : X → Plane) (a b : X) :
    travel F D a b = travel F D b a := by
  unfold travel
  congr 1
  ext s
  exact ⟨reverse_path,reverse_path⟩

theorem travel_triangle (ab : Joined F a b) (bc : Joined F b c) (D : X → Plane) :
    travel F D a c ≤ travel F D a b + travel F D b c := by
  apply sub_le_iff_le_add.mp
  apply le_csInf (show {s | Vary.Path F D a b s}.Nonempty from ab D)
  intro s w
  rw [sub_le_iff_le_add,add_comm,← sub_le_iff_le_add]
  apply le_csInf (show {s | Vary.Path F D b c s}.Nonempty from bc D)
  intro t u
  rw [sub_le_iff_le_add,add_comm]
  exact (Vary.Path.append w u).bound

end UltrametricPotentials.Moments.Collapse
