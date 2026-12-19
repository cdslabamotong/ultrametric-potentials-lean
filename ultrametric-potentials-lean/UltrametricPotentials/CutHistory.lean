import CutRay

/-!
# The sign invariant along the cut

For a chord crossing the current triangulation edge, record an earlier
nonnegative moment. Once the whole current interval lies between the
chord ends, the moment is nonpositive forever. Intermediate vertices
may develop on either side of the line outside the visited triangles.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments
open Set
variable {n : ℕ} {p : ℕ → Plane} {T : Triangulation p n} {i j l k r : ℕ} {s t : ℝ}

def OnEdge (p : ℕ → Plane) (l r : ℕ) (s : ℝ) : Prop :=
  ∃ u ∈ Icc (0:ℝ) 1, axis p s = point (p l) (p r) u

theorem OnEdge.nonneg (h : OnEdge p l r s) (a : 0 ≤ area (p i) (p j) (p l))
    (b : 0 ≤ area (p i) (p j) (p r)) : 0 ≤ torque p i j s := by
  obtain ⟨u,hu,e⟩ := h
  rw [torque,e,along]; exact blend hu a b

theorem OnEdge.nonpos (h : OnEdge p l r s) (a : area (p i) (p j) (p l) ≤ 0)
    (b : area (p i) (p j) (p r) ≤ 0) : torque p i j s ≤ 0 := by
  obtain ⟨u,hu,e⟩ := h
  rw [torque,e,along]; exact blend' hu a b

theorem Hit.after (h : Hit p l r s) : ∀ t, s ≤ t → torque p l r t ≤ 0 := by
  intro t le
  have e := h.line
  rw [affine] at e ⊢
  linarith only [e,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr le)
    (sub_nonpos.mpr (h.right.trans h.left.le))]

structure History (T : Triangulation p n) (l r : ℕ) (s : ℝ) : Prop where
  edge : T.edge l r
  pos : OnEdge p l r s
  earlier : ∀ {i j}, 0 < i → Chord T i j →
    (l < i ∧ i < r ∧ r < j ∨ i < l ∧ l < j ∧ j < r) →
    ∃ u ≤ s, 0 ≤ torque p i j u
  later : ∀ {i j}, 0 < i → Chord T i j → i ≤ l → r ≤ j → ∀ u, s ≤ u → torque p i j u ≤ 0

theorem History.start (e : T.edge 0 r) : History T 0 r 0 := by
  refine ⟨e,⟨0,⟨le_rfl,zero_le_one⟩,by simp [point,Intrinsic.lin]⟩,?_,?_⟩
  · intro i j hi chord cross
    have a := (chord.1.signs e hi (by omega) (by omega)).1
    exact ⟨0,le_rfl,by rw [torque,axis_zero]; exact a.le⟩
  · intro i j hi _ il; omega

theorem History.left (h : History T l r s) (lk : l < k) (kr : k < r)
    (L : T.edge l k) (R : T.edge k r) (st : s < t) (hit : Hit p l k t) :
    History T l k t := by
  have onNew : OnEdge p l k t := hit.closed
  refine ⟨L,onNew,?_,?_⟩
  · intro i j hi c cross
    by_cases old : l < i ∧ i < r ∧ r < j ∨ i < l ∧ l < j ∧ j < r
    · obtain ⟨u,le,a⟩ := h.earlier hi c old
      exact ⟨u,le.trans st.le,a⟩
    have fl := (c.1.signs L (by omega) (by omega) (by omega)).1
    refine ⟨s,st.le,h.pos.nonneg fl.le ?_⟩
    rcases (show j ≤ r by omega).eq_or_lt with eq|lt
    · subst j; simp
    exact (c.enter R (by omega) (by omega) lt).2.le
  · intro i j hi c il kj
    by_cases prev : r ≤ j
    · exact fun u le => h.later hi c il prev u (st.le.trans le)
    have jr : j < r := lt_of_not_ge prev
    have fl : area (p i) (p j) (p l) ≤ 0 := by
      rcases il.eq_or_lt with eq|lt
      · subst i; simp
      exact (c.enter h.edge lt (by omega) jr).1.le
    have fk : area (p i) (p j) (p k) ≤ 0 := by
      rcases kj.eq_or_lt with eq|lt
      · subst j; simp
      exact (c.enter R (by omega) lt jr).1.le
    have a := onNew.nonpos fl fk
    rcases il.eq_or_lt with eq|lt
    · subst i
      rcases kj.eq_or_lt with eq|lt
      · subst j; exact hit.after
      have fr := (c.enter R lk lt jr).2
      exact stays_nonpos st (h.pos.nonneg (by simp) fr.le) a
    obtain ⟨u,le,b⟩ := h.earlier hi c (Or.inr ⟨lt,by omega,jr⟩)
    exact stays_nonpos (le.trans_lt st) b a

theorem History.right (h : History T l r s) (lk : l < k) (kr : k < r)
    (L : T.edge l k) (R : T.edge k r) (st : s < t) (hit : Hit p k r t) :
    History T k r t := by
  have onNew : OnEdge p k r t := hit.closed
  refine ⟨R,onNew,?_,?_⟩
  · intro i j hi c cross
    by_cases old : l < i ∧ i < r ∧ r < j ∨ i < l ∧ l < j ∧ j < r
    · obtain ⟨u,le,a⟩ := h.earlier hi c old
      exact ⟨u,le.trans st.le,a⟩
    have fr := (c.enter R (by omega) (by omega) (by omega)).2
    refine ⟨s,st.le,h.pos.nonneg ?_ fr.le⟩
    rcases (show l ≤ i by omega).eq_or_lt with eq|lt
    · subst i; simp
    exact (c.1.signs L lt (by omega) (by omega)).1.le
  · intro i j hi c ik rj
    by_cases prev : i ≤ l
    · exact fun u le => h.later hi c prev rj u (st.le.trans le)
    have li : l < i := lt_of_not_ge prev
    have fr : area (p i) (p j) (p r) ≤ 0 := by
      rcases rj.eq_or_lt with eq|lt
      · subst j; simp
      exact (c.1.signs h.edge li (by omega) (Or.inr lt)).2.le
    have fk : area (p i) (p j) (p k) ≤ 0 := by
      rcases ik.eq_or_lt with eq|lt
      · subst i; simp
      exact (c.1.signs L li lt (by omega)).2.le
    have a := onNew.nonpos fk fr
    rcases rj.eq_or_lt with eq|lt
    · subst j
      rcases ik.eq_or_lt with eq|lt
      · subst i; exact hit.after
      have fl := (c.1.signs L li lt (Or.inr kr)).1
      exact stays_nonpos st (h.pos.nonneg fl.le (by simp)) a
    obtain ⟨u,le,b⟩ := h.earlier hi c (Or.inl ⟨li,by omega,lt⟩)
    exact stays_nonpos (le.trans_lt st) b a

end UltrametricPotentials.Moments
