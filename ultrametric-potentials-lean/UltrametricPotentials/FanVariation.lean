import TwoTriangles

/-!
# Simultaneous control of convexity, admissibility and the boundary caps

All bounds are in ordinary length units. The parameter controls the
squared length of the distinguished diagonal. Indices run from 0 to n.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Perturb
open Filter Topology

def length (x y : Plane) := Real.sqrt (distSq x y)
def lengths (p : ℕ → Plane) (i j : ℕ) := length (p i) (p j)

def IsSide (n i j : ℕ) : Prop := i+1 = j ∨ (i = 0 ∧ j = n)

/-- On each unordered pair use the lower bound b. Only sides have caps. -/
def Within (n : ℕ) (b cap d : Moments.Table) : Prop :=
  ∀ i j, i < j → j ≤ n → b i j ≤ d i j ∧ (IsSide n i j → d i j ≤ cap i j)

def Slack (n : ℕ) (b d : Moments.Table) : Prop :=
  ∀ i j, i < j → j ≤ n → ¬ IsSide n i j → b i j < d i j

/-- The manuscript's positive orientation. -/
def PositivePolygon (p : ℕ → Plane) (n : ℕ) : Prop :=
  2 ≤ n ∧ ∀ a ≤ n, ∀ b ≤ n, (a+1 = b ∨ (a = n ∧ b = 0)) →
    ∀ c ≤ n, c ≠ a → c ≠ b → 0 < area (p a) (p b) (p c)

/-- Directed sides use n to 0 on the closing edge. -/
def Supports (p : ℕ → Plane) (n : ℕ) (d : ℝ) : Prop :=
  ∀ a ≤ n, ∀ b ≤ n, (a+1 = b ∨ (a = n ∧ b = 0)) →
    ∀ c ≤ n, c ≠ a → c ≠ b → 0 < d * area (p a) (p b) (p c)

variable {n : ℕ} {p q : ℕ → Plane} {b cap : Moments.Table} {d : ℝ}

theorem PositivePolygon.support (h : PositivePolygon p n) : Supports p n 1 := by
  intro a ha b hb adj c hc ca cb
  rw [one_mul]
  exact h.2 a ha b hb adj c hc ca cb

theorem PositivePolygon.strict (h : PositivePolygon p n) : StrictPolygon p n :=
  ⟨h.1,1,h.support⟩

theorem length_sq (a b : Plane) : length a b ^ 2 = distSq a b :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem length_symmetric (a b : Plane) : length a b = length b a := by
  rw [length,distSq_comm,length]

theorem fixed_bounds (old : Within n b cap (lengths p))
    (fix : FixedSides n p q) (slack : Slack n b (lengths q)) : Within n b cap (lengths q) := by
  intro i j lt le
  by_cases side : IsSide n i j
  · have eq : lengths q i j = lengths p i j := congrArg Real.sqrt (fix i j lt le side)
    rw [eq]; exact old i j lt le
  exact ⟨(slack i j lt le side).le,fun a => (side a).elim⟩

theorem preserves_support (f : TwoFaces p) (h : Supports p n d) :
    ∀ᶠ t in 𝓝 (0:ℝ), Supports (move p t) n d := by
  let P := fun a b c t => (a+1 = b ∨ (a = n ∧ b = 0)) → c ≠ a → c ≠ b →
    0 < d * area (move p t a) (move p t b) (move p t c)
  have all : ∀ᶠ t in 𝓝 (0:ℝ), ∀ a ≤ n, ∀ b ≤ n, ∀ c ≤ n, P a b c t := by
    apply eventually_bounded n (fun a t => ∀ b ≤ n, ∀ c ≤ n, P a b c t)
    intro a ha
    apply eventually_bounded n (fun b t => ∀ c ≤ n, P a b c t)
    intro i hi
    apply eventually_bounded n (P a i)
    intro c hc
    by_cases good : (a+1 = i ∨ a = n ∧ i = 0) ∧ c ≠ a ∧ c ≠ i
    · have cont := continuousAt_pi.mp f.cont_zero
      have start := h a ha i hi good.1 c hc good.2.1 good.2.2
      have sign := stays_pos ((continuousAt_const (y := d)).mul
        (cont_area (cont a) (cont i) (cont c))) (by simp only [f.start]; exact start)
      exact sign.mono (fun _ pos _ _ _ => pos)
    exact Eventually.of_forall fun _ adj ca ci => (good ⟨adj,ca,ci⟩).elim
  exact all.mono (fun _ v a ha i hi adj c hc => v a ha i hi c hc adj)

theorem preserves_slack (f : TwoFaces p) (h : Slack n b (lengths p)) :
    ∀ᶠ t in 𝓝 (0:ℝ), Slack n b (lengths (move p t)) := by
  let P := fun i j t => i < j → ¬ IsSide n i j → b i j < lengths (move p t) i j
  have all : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i ≤ n, ∀ j ≤ n, P i j t := by
    apply eventually_bounded n (fun i t => ∀ j ≤ n, P i j t)
    intro i _
    apply eventually_bounded n (P i)
    intro j hj
    by_cases good : i < j ∧ ¬ IsSide n i j
    · have cont := continuousAt_pi.mp f.cont_zero
      have sign := (continuousAt_const (y := b i j)).eventually_lt
        (cont_sq (cont i) (cont j)).sqrt (by simp only [f.start]; exact h i j good.1 hj good.2)
      exact sign.mono (fun _ pos _ _ => pos)
    exact Eventually.of_forall fun _ lt ne => (good ⟨lt,ne⟩).elim
  exact all.mono (fun _ v i j lt hj => v i (lt.le.trans hj) j hj lt)

structure Motion (p : ℕ → Plane) (n : ℕ) (b cap : Moments.Table) (d t : ℝ) : Prop where
  continuous : ContinuousAt (move p) t
  orientation : Supports (move p t) n d
  fixedSides : FixedSides n p (move p t)
  fixedSpokes : ∀ i, i ≠ 2 → distSq (move p t 0) (move p t i) = distSq (p 0) (p i)
  diagonal : distSq (move p t 0) (move p t 2) = distSq (p 0) (p 2) - t
  admissible : Within n b cap (lengths (move p t))
  strict : Slack n b (lengths (move p t))

theorem motion_interval (size : 3 ≤ n) (support : Supports p n d)
    (old : Within n b cap (lengths p)) (slack : Slack n b (lengths p)) :
    move p 0 = p ∧ ∃ δ > 0, ∀ t : ℝ, |t| < δ → Motion p n b cap d t := by
  have f := two_faces (p := p) ⟨by omega,d,support⟩ size
  refine ⟨f.start,small_interval ?_⟩
  apply (f.local_motion.and ((preserves_support f support).and (preserves_slack f slack))).mono
  intro t h
  have fix := h.1.2.sides size
  exact ⟨h.1.1,h.2.1,fix,h.1.2.spokes,h.1.2.diag,fixed_bounds old fix h.2.2,h.2.2⟩

theorem Motion.shorter {t : ℝ} (m : Motion p n b cap d t) (ht : 0 < t) :
    lengths (move p t) 0 2 < lengths p 0 2 := by
  apply Real.sqrt_lt_sqrt (show 0 ≤ distSq (move p t 0) (move p t 2) from
    add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [m.diagonal]
  exact sub_lt_self _ ht

end UltrametricPotentials.Moments.Perturb
