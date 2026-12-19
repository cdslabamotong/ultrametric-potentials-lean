import FanIsometry

/-!
# The actual feasible fan competitor in the no-active-diagonal case

The distance in the predicates below is the infimum over face walks.
The sides and the other fan lengths are fixed in the intrinsic metric.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Perturb
open Filter Topology

def PositiveFan (q : ℕ → Plane) (n : ℕ) : Prop :=
  2 ≤ n ∧ ∀ i, 0 < i → i < n → 0 < area (q 0) (q i) (q (i+1))

structure FeasibleFan (n : ℕ) (b cap : Moments.Table) (q : ℕ → Plane) : Prop where
  positive : PositiveFan q n
  bounds : Within n b cap (fanDist q n)

def SameTable (n : ℕ) (d e : Moments.Table) : Prop :=
  ∀ i ≤ n, ∀ j ≤ n, d i j = e i j

variable {n : ℕ} {p q : ℕ → Plane} {b cap d e : Moments.Table} {t : ℝ}

theorem SameTable.transfer (eq : SameTable n d e) (old : Within n b cap d) :
    Within n b cap e := by
  intro i j lt le
  rw [← eq i (lt.le.trans le) j le]
  exact old i j lt le

theorem SameTable.slack (eq : SameTable n d e) (old : Slack n b d) : Slack n b e := by
  intro i j lt le ne
  rw [← eq i (lt.le.trans le) j le]
  exact old i j lt le ne

theorem PositivePolygon.geometric (h : PositivePolygon p n) : SameTable n (lengths p) (fanDist p n) :=
  fun _ hi _ hj => (h.fan_distance hi hj).symm

theorem PositivePolygon.is_fan (h : PositivePolygon p n) : PositiveFan p n :=
  ⟨h.1,fun i hi lt => h.at_root hi (Nat.lt_succ_self i) lt⟩

theorem Motion.polygon (m : Motion p n b cap 1 t) (size : 3 ≤ n) : PositivePolygon (move p t) n := by
  refine ⟨by omega,?_⟩
  intro a ha i hi adj c hc ca ci
  simpa only [one_mul] using m.orientation a ha i hi adj c hc ca ci

/-- All metric conditions on the comparison fan. The old distance table
may come from an arbitrary triangulation. -/
structure FanChange (p : ℕ → Plane) (n : ℕ) (b cap d : Moments.Table)
    (t : ℝ) (q : ℕ → Plane) : Prop where
  fixed : ∀ i, i ≠ 1 → i ≠ 2 → q i = p i
  convex : PositivePolygon q n
  feasible : FeasibleFan n b cap q
  slack : Slack n b (fanDist q n)
  sides : ∀ i j, i < j → j ≤ n → IsSide n i j → fanDist q n i j = d i j
  spokes : ∀ i ≤ n, i ≠ 2 → fanDist q n 0 i = d 0 i
  diagonal : fanDist q n 0 2 ^ 2 = d 0 2 ^ 2 - t

theorem Motion.fan_change (m : Motion p n b cap 1 t) (size : 3 ≤ n)
    (orig : SameTable n d (lengths p)) : FanChange p n b cap d t (move p t) := by
  have h := m.polygon size
  refine ⟨fixed p t,h,⟨h.is_fan,h.geometric.transfer m.admissible⟩,
    h.geometric.slack m.strict,?_,?_,?_⟩
  · intro i j lt le side
    rw [h.fan_distance (lt.le.trans le) le,orig i (lt.le.trans le) j le]
    exact congrArg Real.sqrt (m.fixedSides i j lt le side)
  · intro i le ne
    rw [h.fan_distance (Nat.zero_le _) le,orig 0 (Nat.zero_le _) i le]
    exact congrArg Real.sqrt (m.fixedSpokes i ne)
  · rw [h.fan_squared (Nat.zero_le _) (by omega),orig 0 (Nat.zero_le _) 2 (by omega),
      lengths,length_sq]
    exact m.diagonal

theorem FanChange.decreases (h : FanChange p n b cap d t q) (pos : 0 < t) :
    fanDist q n 0 2 ^ 2 < d 0 2 ^ 2 := by rw [h.diagonal]; exact sub_lt_self _ pos

theorem FanChange.fixed_sides (h : FanChange p n b cap d t q) (orig : SameTable n d (lengths p)) :
    FixedSides n p q := by
  intro i j lt le adj
  have hi := lt.le.trans le
  rw [← h.convex.fan_squared hi le,h.sides _ _ lt le adj,orig _ hi _ le]
  exact length_sq _ _

/-- The explicit path is continuous at every parameter in an open interval.
All pairwise intrinsic distances on the fan are continuous there too. -/
theorem fan_path (size : 3 ≤ n) (poly : PositivePolygon p n) (orig : SameTable n d (lengths p))
    (old : Within n b cap d) (slack : Slack n b d) :
    move p 0 = p ∧ ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      ContinuousAt (move p) t ∧
      (∀ i ≤ n, ∀ j ≤ n, ContinuousAt (fun u => fanDist (move p u) n i j) t) ∧
      FanChange p n b cap d t (move p t) := by
  obtain ⟨start,δ,pos,valid⟩ := motion_interval size poly.support
    (orig.transfer old) (orig.slack slack)
  refine ⟨start,δ,pos,?_⟩
  intro u hu
  have m := valid u hu
  refine ⟨m.continuous,?_,m.fan_change size orig⟩
  intro i hi j hj
  have cont := continuousAt_pi.mp m.continuous
  have euclidean : ContinuousAt (fun t => lengths (move p t) i j) u :=
    (cont_sq (cont i) (cont j)).sqrt
  apply euclidean.congr
  have near : ∀ᶠ t in 𝓝 u, |t| < δ :=
    (continuousAt_id.abs).eventually_lt continuousAt_const hu
  exact near.mono fun t ht => ((valid t ht).polygon size).geometric i hi j hj

/-- Every sufficiently small prescribed positive decrease of the
squared length of 02 gives an admissible positive fan. -/
theorem section_5_4 (size : 3 ≤ n) (poly : PositivePolygon p n)
    (orig : SameTable n d (lengths p)) (old : Within n b cap d) (slack : Slack n b d) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ →
      ∃ q, FanChange p n b cap d t q ∧ fanDist q n 0 2 ^ 2 < d 0 2 ^ 2 := by
  obtain ⟨_,δ,pos,valid⟩ := fan_path size poly orig old slack
  refine ⟨δ,pos,?_⟩
  intro u hu lt
  have change := (valid u (by rwa [abs_of_pos hu])).2.2
  exact ⟨move p u,change,change.decreases hu⟩

end UltrametricPotentials.Moments.Perturb
