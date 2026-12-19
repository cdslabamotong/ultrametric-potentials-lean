import MomentPlane

/-!
# Positive triangulation in boundary order

The corners are numbered 0,...,n counterclockwise. A triangle on an
interval edge lr splits the subpolygon [l,r] into [l,k] and [k,r].
Only unordered incidence, with no orientation sign, enters the definition
of an admissible chord.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments

structure Triangulation (p : ℕ → Plane) (n : ℕ) where
  edge : ℕ → ℕ → Prop
  root : edge 0 n
  split : ∀ {l r}, edge l r → l+1 < r →
    ∃ k, l < k ∧ k < r ∧ edge l k ∧ edge k r ∧ 0 < area (p l) (p k) (p r)

variable {p : ℕ → Plane} {n l k r i j : ℕ}

def Exit (T : Triangulation p n) (i j : ℕ) : Prop :=
  ∀ ⦃l r⦄, T.edge l r → l < i → i < r → (j < l ∨ r < j) → Meet (p i) (p j) (p l) (p r)

def Chord (T : Triangulation p n) (i j : ℕ) : Prop := Exit T i j ∧ Exit T j i

variable {T : Triangulation p n}

theorem Chord.symm (h : Chord T i j) : Chord T j i := ⟨h.2,h.1⟩

/-- A visible chord starting inside a subpolygon and leaving it has
the indicated signs at the ends of the separating edge. This is proved
by descent to the triangle at its starting corner. -/
theorem Exit.signs (h : Exit T i j) {l r : ℕ} (e : T.edge l r) (a : l < i) (b : i < r)
    (out : j < l ∨ r < j) :
    0 < area (p i) (p j) (p l) ∧ area (p i) (p j) (p r) < 0 := by
  have m := h e a b out
  obtain ⟨k,lk,kr,left,right,face⟩ := T.split e (by omega)
  rcases lt_trichotomy i k with ik|ik|ik
  · have hl := (Exit.signs h left a ik (by omega)).1
    exact ⟨hl,m.right_neg hl⟩
  · subst i; exact m.from_face face
  · have hr := (Exit.signs h right ik b (by omega)).2
    exact ⟨m.left_pos hr,hr⟩
termination_by r-l
decreasing_by all_goals omega

theorem Chord.enter (h : Chord T i j) (e : T.edge l r) (a : i < l) (b : l < j) (c : j < r) :
    area (p i) (p j) (p l) < 0 ∧ 0 < area (p i) (p j) (p r) := by
  have s := h.2.signs e b c (Or.inl a)
  rw [flip (p i) (p j),flip (p i) (p j)] at s
  exact ⟨neg_pos.mp s.1,neg_neg_iff_pos.mp s.2⟩

/-- Height relative to the initial boundary side 01. -/
def height (p : ℕ → Plane) (i : ℕ) : ℝ := area (p 0) (p 1) (p i)

@[simp] theorem height_zero (p : ℕ → Plane) : height p 0 = 0 := repeatLeft _ _
@[simp] theorem height_one (p : ℕ → Plane) : height p 1 = 0 := repeatRight _ _

def Above (T : Triangulation p n) (l : ℕ) : Prop :=
  ∀ i, 0 < i → i ≤ l → Chord T 0 i → 0 ≤ height p i

theorem Above.grow (h : Above T l) (e : T.edge l k) (pos : 0 < l)
    (hl : 0 ≤ height p l) (hk : 0 ≤ height p k) : Above T k := by
  intro i hi le c
  rcases le.lt_or_eq with lt|eq
  · rcases le_or_gt i l with il|il
    · exact h i hi il c
    · obtain ⟨t,ht,u,hu,z⟩ := c.2 e il lt (Or.inl pos)
      have m : Meet (p 0) (p i) (p l) (p k) := by
        refine ⟨1-t,⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩,u,hu,?_⟩
        rw [← z,point,point,sub_sub_cancel,Intrinsic.lin_swap]
      exact m.height hl hk
  · exact eq ▸ hk

/-- Between consecutive spokes, a ray from zero meets the opposite edge. -/
theorem Above.fan {k : ℕ} (e : T.edge 0 k) (bound : ∀ i, 1 < i → i ≤ k → T.edge 0 i →
    0 < height p i) : Above T k := by
  by_cases big : 1 < k
  · obtain ⟨a,ha,ak,left,right,_⟩ := T.split e (by omega)
    have u := Above.fan left (fun i hi le edge => bound i hi (by omega) edge)
    have z : 0 ≤ height p a := by
      by_cases b : 1 < a
      · exact (bound a b ak.le left).le
      rw [show a = 1 by omega,height_one]
    exact u.grow right ha z (bound k big le_rfl e).le
  · intro i hi le _
    rw [show i = 1 by omega,height_one]
termination_by k
decreasing_by omega

end UltrametricPotentials.Moments
