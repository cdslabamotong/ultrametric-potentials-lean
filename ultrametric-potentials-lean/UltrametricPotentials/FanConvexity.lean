import SpokeOrder

/-!
# From the spoke signs in Lemma 5.1 to the supporting sides of Lemma 5.2

On an interval lr of the triangulation, a vertex i between l and r
lies strictly on the prescribed side of its base. At either endpoint
the same strict test holds against any spoke outside the interval.
All three claims are proved together by induction on the interval.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments
variable {n i : ℕ} {p : ℕ → Plane} {T : Triangulation p n}

structure IntervalSigns (T : Triangulation p n) (l i r : ℕ) : Prop where
  base : 0 < area (p l) (p i) (p r)
  left : ∀ q ≤ n, q < l ∨ r < q → adjacent T l q → 0 < area (p l) (p i) (p q)
  right : ∀ q ≤ n, q < l ∨ r < q → adjacent T r q → 0 < area (p r) (p q) (p i)

theorem cycle_pos {a b c : Plane} (h : 0 < area a b c) : 0 < area b c a :=
  (rotate a b c).symm ▸ h

theorem OrderedStars.interval (stars : OrderedStars T) {l r : ℕ} (base : T.edge l r)
    (li : l < i) (ir : i < r) (rn : r ≤ n) : IntervalSigns T l i r := by
  obtain ⟨k,lk,kr,L,R,face⟩ := T.split base (by omega)
  have lr : adjacent T l r := Or.inl ⟨by omega,base⟩
  have lk' : adjacent T l k := Or.inl ⟨lk,L⟩
  have kr' : adjacent T k r := Or.inl ⟨kr,R⟩
  have leftTest (q : ℕ) (qn : q ≤ n) (out : q < l ∨ r < q) (e : adjacent T l q) :
      0 < area (p l) (p k) (p q) :=
    stars l (by omega) k (by omega) q qn (by unfold turn; omega) lk' e
  have rightTest (q : ℕ) (qn : q ≤ n) (out : q < l ∨ r < q) (e : adjacent T r q) :
      0 < area (p r) (p q) (p k) :=
    stars r rn q qn k (by omega) (by unfold turn; omega) e kr'.symm
  rcases lt_trichotomy i k with ik|ik|ik
  · have small := stars.interval L li ik (by omega)
    have a := small.left r rn (Or.inr kr) lr
    have b := small.right r rn (Or.inr kr) kr'
    refine ⟨a,fun q qn out e => small.left q qn (by omega) e,?_⟩
    intro q qn out e
    have c := stars r rn q qn l (by omega) (by unfold turn; omega) e lr.symm
    exact sector_test_left (cycle_pos (cycle_pos face)) (cycle_pos (cycle_pos a))
      (cycle_pos b) c (rightTest q qn out e)
  · subst i; exact ⟨face,leftTest,rightTest⟩
  · have small := stars.interval R ik ir rn
    have a := small.left l (by omega) (Or.inl lk) lk'.symm
    have b := small.right l (by omega) (Or.inl lk) lr.symm
    refine ⟨cycle_pos b,?_,fun q qn out e => small.right q qn (by omega) e⟩
    intro q qn out e
    have c := stars l (by omega) r rn q qn (by unfold turn; omega) lr e
    exact sector_test face (cycle_pos (cycle_pos a)) (cycle_pos b) (leftTest q qn out e) c
termination_by r-l
decreasing_by all_goals omega

variable {X : Type*} [MetricSpace X] {C : Finset X} {v : ℕ → X} {F : Finset (Set X)}
  {D : X → Plane} {S : Triangulation (D ∘ v) n} {σ : Table}

theorem Indexed.strict_polygon (M : Indexed D C F v S) (size : 2 ≤ n)
    (e : Equilibrium (D ∘ v) n σ) (law : DiagonalLaw C v n σ) : StrictPolygon (D ∘ v) n := by
  refine ⟨size,1,?_⟩
  intro a ha b hb side c hc ca cb
  have endpt : shift n b 0 = b := by simp [shift,hb]
  have start : shift n b n = a := by unfold shift; split <;> omega
  obtain ⟨i,hi,eq⟩ := shift_surj hb hc
  have ip : 0 < i := by
    by_contra! z
    have f : i = 0 := by omega
    rw [f,endpt] at eq
    exact cb eq.symm
  have top : i < n := by
    by_contra! z
    have f : i = n := by omega
    rw [f,start] at eq
    exact ca eq.symm
  have m := M.reindexed size b hb
  have stars := m.ordered_stars size (e.shifted hb) (law.shifted e hb)
  have f := (stars.interval (M.reroot size b hb).root ip top le_rfl).base
  simpa only [one_mul,Function.comp_apply,start,endpt,eq] using cycle_pos (cycle_pos f)

theorem DiagonalLaw.nonneg (law : DiagonalLaw C v n σ) : NonnegDiagonals n σ := by
  intro i j gap le second
  obtain ⟨pos,zero⟩ := law i j gap le second
  by_cases h : Clear C (v i) (v j)
  · exact (pos h).le
  · exact (zero h).ge

/-- End-to-end stress inequality with exactly the disk and stress
inputs of the geometric statement of Lemma 5.1. -/
theorem disk_stress_nonpos (M : Indexed D C F v S) (size : 2 ≤ n)
    (e : Equilibrium (D ∘ v) n σ) (stress : VisibleStress D C v n σ) (z : FieldValues) :
    stressForm n σ z ≤ 0 := by
  have law := M.visible_stress_iff.mp stress
  exact lemma_5_2 (M.strict_polygon size e law) e law.nonneg z

end UltrametricPotentials.Moments
