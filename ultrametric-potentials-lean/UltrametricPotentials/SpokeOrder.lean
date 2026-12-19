import Reroot
import VisibleChord
import Lemma52

/-!
# Cyclic order of all spokes incident at a corner

Use the strict determinant conclusions from the proof of Lemma 5.1.
The cyclic order is preserved upon changing the root.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments

theorem four_rays (o h a b c : Plane) :
    area o h b * area o a c =
      area o h a * area o b c + area o a b * area o h c := by
  unfold area Tight.orient
  ring

/-- If the direction ob lies inside the positive sector from oa to oc,
every linear test positive at oa and oc is positive at ob. -/
theorem sector_test {o a b c q : Plane}
    (ac : 0 < area o a c) (ab : 0 < area o a b) (bc : 0 < area o b c)
    (aq : 0 < area o a q) (cq : 0 < area o c q) : 0 < area o b q := by
  have sign := add_pos (mul_pos ab cq) (mul_pos bc aq)
  rw [← four_rays] at sign
  exact pos_of_mul_pos_right sign ac.le

theorem sector_test_left {o a b c q : Plane}
    (ac : 0 < area o a c) (ab : 0 < area o a b) (bc : 0 < area o b c)
    (qa : 0 < area o q a) (qc : 0 < area o q c) : 0 < area o q b := by
  have sign := add_pos (mul_pos qa bc) (mul_pos ab qc)
  rw [← four_rays] at sign
  exact pos_of_mul_pos_left sign ac.le

variable {n i j l r : ℕ} {p : ℕ → Plane} {X : Type*} [MetricSpace X] {C : Finset X}
  {v : ℕ → X} {F : Finset (Set X)} {D : X → Plane} {T : Triangulation (D ∘ v) n}
  {σ : Table}

def OrderedStars (S : Triangulation p n) : Prop :=
  ∀ a ≤ n, ∀ i ≤ n, ∀ j ≤ n, turn a i j → adjacent S a i → adjacent S a j →
    0 < area (p a) (p i) (p j)

theorem Indexed.spoke_order (M : Indexed D C F v T)
    (signs : ∀ a, 1 < a → a ≤ n → T.edge 0 a → 0 < height (D ∘ v) a)
    {j : ℕ} (hi : 0 < i) (ij : i < j) (a : T.edge 0 i) (b : T.edge 0 j) :
    0 < area (D (v 0)) (D (v i)) (D (v j)) := by
  by_cases one : i = 1
  · subst i; exact signs j ij (M.bound b) b
  obtain ⟨k,s,f⟩ := M.last_face b (by omega)
  have le : i ≤ k := le_of_not_gt (fun lt => s.2.2.2.2 i lt ij a)
  rcases le.eq_or_lt with eq|lt
  · subst i; exact f
  have earlier := M.spoke_order signs hi lt a s.2.2.1
  have x : 0 < area (D (v 0)) (D (v 1)) (D (v i)) := signs i (by omega) (M.bound a) a
  have y : 0 < area (D (v 0)) (D (v 1)) (D (v k)) := signs k (by omega) (M.bound s.2.2.1) s.2.2.1
  have z : 0 < area (D (v 0)) (D (v 1)) (D (v j)) := signs j (by omega) (M.bound b) b
  have sign := add_pos (mul_pos x f) (mul_pos earlier z)
  rw [← four_rays] at sign
  exact pos_of_mul_pos_right sign y.le
termination_by j
decreasing_by exact s.2.1

theorem Indexed.ordered_stars (M : Indexed D C F v T) (size : 2 ≤ n)
    (e : Equilibrium (D ∘ v) n σ) (law : DiagonalLaw C v n σ) : OrderedStars T := by
  intro a ha i hi j hj cyclic left right
  have root : shift n a 0 = a := by simp [shift,ha]
  obtain ⟨b,hb,eqb⟩ := shift_surj ha hi
  obtain ⟨c,hc,eqc⟩ := shift_surj ha hj
  have order : turn 0 b c := by
    apply (turn_shift ha (Nat.zero_le _) hb hc).mp
    rwa [root,eqb,eqc]
  unfold turn at order
  have L : (M.reroot size a ha).edge 0 b :=
    ⟨by omega,hb,by rwa [root,eqb]⟩
  have R : (M.reroot size a ha).edge 0 c :=
    ⟨by omega,hc,by rwa [root,eqc]⟩
  have m := M.reindexed size a ha
  have signs := intrinsic_moments m (e.shifted ha) (law.shifted e ha)
  have h := m.spoke_order signs (by omega) (by omega) L R
  simpa only [Function.comp_apply,root,eqb,eqc] using h

end UltrametricPotentials.Moments
