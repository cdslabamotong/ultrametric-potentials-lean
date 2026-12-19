import CyclicStress

/-!
# Reading one triangulation from either side of an edge

Use the original incidence data to locate the outside triangle of an
internal diagonal. This suffices to construct every cyclic renumbering.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments

variable {n i j k a b l r : ℕ} {p : ℕ → Plane} {T : Triangulation p n}

def adjacent (T : Triangulation p n) (i j : ℕ) : Prop :=
  (i < j ∧ T.edge i j) ∨ (j < i ∧ T.edge j i)

def turn (i k j : ℕ) : Prop :=
  (i < k ∧ k < j) ∨ (k < j ∧ j < i) ∨ (j < i ∧ i < k)

theorem adjacent.symm (h : adjacent T i j) : adjacent T j i := Or.symm h
theorem adjacent.ne (h : adjacent T i j) : i ≠ j := by unfold adjacent at h; omega

theorem shift_inj (_ha : a ≤ n) (hi : i ≤ n) (hj : j ≤ n)
    (eq : shift n a i = shift n a j) : i = j := by
  unfold shift at eq; split_ifs at eq <;> omega

theorem shift_surj (ha : a ≤ n) (hi : i ≤ n) : ∃ k ≤ n, shift n a k = i := by
  by_cases h : a ≤ i
  · refine ⟨i-a,by omega,?_⟩; unfold shift; split <;> omega
  · refine ⟨i+(n+1)-a,by omega,?_⟩; unfold shift; split <;> omega

theorem turn_shift (_ha : a ≤ n) (hi : i ≤ n) (hk : k ≤ n) (hj : j ≤ n) :
    turn (shift n a i) (shift n a k) (shift n a j) ↔ turn i k j := by
  unfold turn shift
  split_ifs <;> omega

theorem side {l r : ℕ} (e : T.edge l r) (li : l ≤ i) (ir : i < r) : T.edge i (i+1) := by
  by_cases small : l+1 = r
  · rwa [show i = l by omega,small]
  obtain ⟨k,lk,kr,L,R,_⟩ := T.split e (by omega)
  rcases lt_or_ge i k with lt|ge
  · exact side L li lt
  · exact side R ge ir
termination_by r-l
decreasing_by all_goals omega

variable {X : Type*} [MetricSpace X] {C : Finset X} {v : ℕ → X}
  {F : Finset (Set X)} {D : X → Plane} {S : Triangulation (D ∘ v) n}

namespace Indexed
variable (M : Indexed D C F v S)
include M

theorem cofacial (e : adjacent S i j) : ∃ W ∈ F, v i ∈ W ∧ v j ∈ W := by
  rcases e with ⟨lt,h⟩|⟨lt,h⟩
  · exact M.edge h lt
  obtain ⟨W,hw,x,y⟩ := M.edge h lt
  exact ⟨W,hw,y,x⟩

theorem noncross (e : adjacent S l r) (a : turn l i r) (b : turn r j l)
    (hi : i ≤ n) (hj : j ≤ n) {W : Set X} (hw : W ∈ F)
    (x : v i ∈ W) (y : v j ∈ W) : False := by
  unfold turn at a b
  rcases e with ⟨lt,h⟩|⟨lt,h⟩
  · have := M.order h W hw ⟨i,by omega,by omega,x⟩ j hj y
    omega
  · have := M.order h W hw ⟨j,by omega,by omega,y⟩ i hi x
    omega

/-- The triangle on the far side of an edge strictly below the root. -/
theorem outside {l r : ℕ} (e : S.edge l r) (edge : S.edge i j)
    (li : l ≤ i) (ij : i < j) (jr : j ≤ r) (diff : l < i ∨ j < r) :
    ∃ k ≤ n, turn j k i ∧ adjacent S j k ∧ adjacent S k i ∧
      0 < area (D (v j)) (D (v k)) (D (v i)) := by
  obtain ⟨k,lk,kr,L,R,face⟩ := S.split e (by omega)
  have rn := M.bound e
  have sep : j ≤ k ∨ k ≤ i := by
    by_contra! bad
    obtain ⟨W,hw,x,y⟩ := M.edge edge ij
    rcases diff with lt|lt
    · have := M.order L W hw ⟨i,lt,bad.2,x⟩ j (by omega) y
      omega
    · have := M.order R W hw ⟨j,bad.1,lt,y⟩ i (by omega) x
      omega
  rcases sep with jk|ki
  · by_cases sub : l < i ∨ j < k
    · exact outside L edge li ij jk sub
    have il : i = l := by omega
    have eq : j = k := by omega
    subst i; subst j
    refine ⟨r,rn,by unfold turn; omega,Or.inl ⟨kr,R⟩,Or.inr ⟨lk.trans kr,e⟩,?_⟩
    rw [rotate (D (v l))]
    exact face
  · by_cases sub : k < i ∨ j < r
    · exact outside R edge ki ij jr sub
    have ik : i = k := by omega
    have eq : j = r := by omega
    subst i; subst j
    refine ⟨l,by omega,by unfold turn; omega,Or.inr ⟨lk.trans kr,e⟩,Or.inl ⟨lk,L⟩,?_⟩
    rw [← rotate _ _ (D (v k))]
    exact face
termination_by r-l
decreasing_by all_goals omega

/-- A directed edge with a nonempty forward arc has a triangle on that side. -/
theorem forward (e : adjacent S i j) (mid : turn i b j) (bn : b ≤ n) :
    ∃ k ≤ n, turn i k j ∧ adjacent S i k ∧ adjacent S k j ∧
      0 < area (D (v i)) (D (v k)) (D (v j)) := by
  unfold turn at mid
  rcases e with ⟨ij,h⟩|⟨ji,h⟩
  · obtain ⟨k,ik,kj,L,R,face⟩ := S.split h (by omega)
    exact ⟨k,M.bound L,Or.inl ⟨ik,kj⟩,Or.inl ⟨ik,L⟩,Or.inl ⟨kj,R⟩,face⟩
  · exact M.outside S.root h (Nat.zero_le _) ji (M.bound h) (by omega)

end Indexed
end UltrametricPotentials.Moments
