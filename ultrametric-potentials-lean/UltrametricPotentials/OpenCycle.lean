import SideMotion
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Vary
open Filter Topology Perturb
variable {n i j : ℕ} {p u : Config} {m : Moments.Table}

structure Regular (p : Config) (n : ℕ) : Prop where
  size : 2 ≤ n
  positive : ∀ i j, i < j → j ≤ n → IsSide n i j → 0 < distSq (p i) (p j)
  pivot : ∃ k, 0 < k ∧ k < n ∧ area (p (k-1)) (p (k+1)) (p k) ≠ 0

def Matches (p u : Config) (n : ℕ) (m : Moments.Table) : Prop :=
  ∀ i j, i < j → j ≤ n → IsSide n i j → change p u i j = m i j

def Goal (p u : Config) (n : ℕ) (m : Moments.Table) (i : ℕ) (f : ℝ → Plane) :=
  ∃ w, Vel f (p i) w ∧ (Matches p u n m → w = u i)

def Exact (p : Config) (m : Moments.Table) (i j : ℕ) (f g : ℝ → Plane) :=
  ∀ᶠ t in 𝓝 (0:ℝ), distSq (f t) (g t) = distSq (p i) (p j) + t*m i j

theorem Goal.left {f : ℝ → Plane} (reg : Regular p n) (h : Goal p u n m i f)
    (lt : i < j) (le : j ≤ n) (adj : IsSide n i j) :
    Goal p u n m j (extend f (p i) (p j) (u j) (m i j)) ∧
    Exact p m i j f (extend f (p i) (p j) (u j) (m i j)) := by
  obtain ⟨w,v,k⟩ := h
  have pos := reg.positive _ _ lt le adj
  obtain ⟨_,y,a⟩ := extend_velocity v (u j) (m i j) pos
  refine ⟨⟨_,y,fun eq => a ?_⟩,extend_length v _ _ pos⟩
  rw [k eq]; exact eq i j lt le adj

theorem Goal.right {g : ℝ → Plane} (reg : Regular p n) (h : Goal p u n m j g)
    (lt : i < j) (le : j ≤ n) (adj : IsSide n i j) :
    Goal p u n m i (extend g (p j) (p i) (u i) (m i j)) ∧
    Exact p m i j (extend g (p j) (p i) (u i) (m i j)) g := by
  obtain ⟨w,v,k⟩ := h
  have pos : 0 < distSq (p j) (p i) := by rw [distSq_comm]; exact reg.positive _ _ lt le adj
  obtain ⟨_,y,a⟩ := extend_velocity v (u i) (m i j) pos
  refine ⟨⟨_,y,fun eq => a ?_⟩,?_⟩
  · rw [k eq,ds_swap]; exact eq i j lt le adj
  apply (extend_length v (u i) (m i j) pos).mono
  intro t eq
  rw [distSq_comm,eq,distSq_comm (p j)]

def forward (p u : Config) (m : Moments.Table) : ℕ → ℝ → Plane
  | 0 => linearPath (p 0) (u 0)
  | i+1 => extend (forward p u m i) (p i) (p (i+1)) (u (i+1)) (m i (i+1))

def backward (p u : Config) (n : ℕ) (m : Moments.Table) : ℕ → ℝ → Plane
  | 0 => extend (linearPath (p 0) (u 0)) (p 0) (p n) (u n) (m 0 n)
  | k+1 => extend (backward p u n m k) (p (n-k)) (p (n-(k+1))) (u (n-(k+1))) (m (n-(k+1)) (n-k))

theorem fwd (r : Regular p n) (u : Config) (m : Moments.Table) (i : ℕ) (h : i ≤ n) :
    Goal p u n m i (forward p u m i) := by
  induction i with
  | zero => exact ⟨_,linear_vel _ _,fun _ => rfl⟩
  | succ i ih => exact ((ih (by omega)).left r (Nat.lt_succ_self _) h (Or.inl rfl)).1

theorem closing (r : Regular p n) (u : Config) (m : Moments.Table) :
    Goal p u n m n (backward p u n m 0) ∧ Exact p m 0 n (forward p u m 0) (backward p u n m 0) :=
  (fwd r u m 0 (Nat.zero_le _)).left r (by have := r.size; omega) le_rfl (Or.inr ⟨rfl,rfl⟩)

theorem back (r : Regular p n) (u : Config) (m : Moments.Table) (k : ℕ) (h : k < n) :
    Goal p u n m (n-k) (backward p u n m k) := by
  induction k with
  | zero => exact (closing r u m).1
  | succ k ih =>
    have adj : IsSide n (n-(k+1)) (n-k) := Or.inl (by omega)
    exact ((ih (by omega)).right r (by omega) (by omega) adj).1

def arm (p u : Config) (n : ℕ) (m : Moments.Table) (k i : ℕ) :=
  if i < k then forward p u m i else backward p u n m (n-i)

theorem arm_goal (r : Regular p n) (u : Config) (m : Moments.Table) {k : ℕ}
    (kp : 0 < k) (hi : i ≤ n) : Goal p u n m i (arm p u n m k i) := by
  unfold arm
  split
  · exact fwd r u m _ hi
  have g := back r u m (n-i) (by omega)
  rwa [show n-(n-i) = i by omega] at g

theorem arm_edge (r : Regular p n) (u : Config) (m : Moments.Table) {k : ℕ}
    (kp : 0 < k) (kn : k < n) (lt : i < j) (le : j ≤ n) (adj : IsSide n i j)
    (left : i ≠ k) (right : j ≠ k) :
    Exact p m i j (arm p u n m k i) (arm p u n m k j) := by
  rcases adj with eq|⟨rfl,rfl⟩
  · by_cases h : j < k
    · rw [arm,arm,if_pos (by omega : i < k),if_pos h]
      subst j
      exact ((fwd r u m i (lt.le.trans le)).left r lt le (Or.inl rfl)).2
    rw [arm,arm,if_neg (by omega : ¬ i < k),if_neg h]
    have z := ((back r u m (n-j) (by omega)).right r
      (i:=n-(n-j+1)) (by omega) (by omega) (Or.inl (by omega))).2
    rw [show n-(n-j+1) = i by omega,show n-(n-j) = j by omega] at z
    rw [show n-i = n-j+1 by omega,backward]
    rw [show n-(n-j+1) = i by omega,show n-(n-j) = j by omega]
    exact z
  · rw [arm,arm,if_pos kp,if_neg (not_lt.mpr kn.le),Nat.sub_self]
    exact (closing r u m).2

end UltrametricPotentials.Moments.Vary
