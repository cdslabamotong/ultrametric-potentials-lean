import OpenCycle
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Vary
open Filter Topology Perturb
variable {p u : Config} {n : ℕ} {m : Moments.Table}

def Tracks (p : Config) (n : ℕ) (m : Moments.Table) (q : ℝ → Config) :=
  ∀ i j, i < j → j ≤ n → IsSide n i j →
    Exact p m i j (fun t => q t i) (fun t => q t j)

theorem Regular.lift (r : Regular p n) (u : Config) (m : Moments.Table) :
    ∃ q x, Jet q p x ∧ Tracks p n m q ∧ (Matches p u n m → x = u) := by
  obtain ⟨k,kp,kn,face⟩ := r.pivot
  let A := arm p u n m k
  have ga (i : ℕ) (hi : i ≤ n) : Goal p u n m i (A i) := arm_goal r u m kp hi
  obtain ⟨a,L,la⟩ := ga (k-1) (by omega)
  obtain ⟨b,R,rb⟩ := ga (k+1) kn
  obtain ⟨h,w,hw,near,det⟩ := close_corner L R face (m (k-1) k) (m k (k+1))
  let F := fun i => if i = k then h else if i ≤ n then A i else linearPath (p i) (u i)
  have rest (i : ℕ) (hi : i ≤ n) (ne : i ≠ k) : F i = A i := by simp [F,hi,ne]
  have all (i : ℕ) : Goal p u n m i (F i) := by
    by_cases same : i = k
    · subst i
      rw [show F k = h by simp [F]]
      refine ⟨_,hw,fun eq => det _ ?_ ?_⟩
      · rw [la eq]; exact eq (k-1) k (by omega) kn.le (Or.inl (by omega))
      · rw [rb eq,ds_swap]; exact eq k (k+1) (by omega) kn (Or.inl rfl)
    by_cases hi : i ≤ n
    · rw [rest i hi same]; exact ga i hi
    rw [show F i = linearPath (p i) (u i) by simp [F,same,hi]]
    exact ⟨_,linear_vel _ _,fun _ => rfl⟩
  unfold Goal at all
  choose x vel agree using all
  refine ⟨fun t i => F i t,x,vel,?_,fun eq => funext fun i => agree i eq⟩
  intro i j ij jn side
  change Exact p m i j (F i) (F j)
  have il := ij.le.trans jn
  have mid : F k = h := by simp [F]
  by_cases a : j = k
  · subst j
    have eq : i = k-1 := by unfold IsSide at side; omega
    subst i
    rw [mid,rest _ il (by omega)]
    exact near.mono fun _ e => e.1
  by_cases z : i = k
  · subst i
    have eq : j = k+1 := by unfold IsSide at side; omega
    subst j
    rw [mid,rest _ jn (by omega)]
    apply near.mono
    intro t e
    rw [distSq_comm, e.2,distSq_comm (p (k+1))]
  rw [rest _ il z,rest _ jn a]
  exact arm_edge r u m kp kn ij jn side z a

theorem Regular.onto (r : Regular p n) (m : Moments.Table) : ∃ x, Matches p x n m := by
  obtain ⟨q,x,jet,h,_⟩ := r.lift (fun _ => (0,0)) m
  refine ⟨x,?_⟩
  intro i j ij jn side
  exact ((jet.edge i j).congr (g:=fun t => distSq (p i) (p j)+t*m i j)
    (h i j ij jn side)).unique (line _ _)

theorem Regular.realize (r : Regular p n) (h : Matches p u n m) :
    ∃ q, Jet q p u ∧ Tracks p n m q := by
  obtain ⟨q,x,jet,k,eq⟩ := r.lift u m
  exact ⟨q,eq h ▸ jet,k⟩

theorem ear_exists {T : Triangulation p n} {l r : ℕ}
    (e : T.edge l r) (gap : l+1 < r) :
    ∃ k, l < k ∧ k < r ∧ 0 < area (p (k-1)) (p k) (p (k+1)) := by
  obtain ⟨k,lk,kr,L,R,pos⟩ := T.split e gap
  by_cases a : l+1 < k
  · obtain ⟨i,li,ik,h⟩ := ear_exists L a
    exact ⟨i,li,ik.trans kr,h⟩
  by_cases b : k+1 < r
  · obtain ⟨i,ki,ir,h⟩ := ear_exists R b
    exact ⟨i,lk.trans ki,ir,h⟩
  refine ⟨k,lk,kr,?_⟩
  rwa [show k-1 = l by omega,show k+1 = r by omega]
termination_by r-l
decreasing_by all_goals omega

variable {X : Type*} [MetricSpace X] {C : Finset X} {v : ℕ → X} {F : Finset (Set X)}
  {D : X → Plane} {T : Triangulation (D ∘ v) n}

theorem side_edge (S : Triangulation p n) {i j : ℕ} (lt : i < j) (le : j ≤ n)
    (adj : IsSide n i j) : S.edge i j := by
  rcases adj with eq|⟨rfl,rfl⟩
  · subst j; exact side S.root (Nat.zero_le _) (by omega)
  exact S.root

theorem regular_disk (M : Indexed D C F v T) (size : 2 ≤ n) : Regular (D ∘ v) n := by
  obtain ⟨k,kp,kn,pos⟩ := ear_exists T.root size
  refine ⟨size,?_,k,kp,kn,?_⟩
  · intro i j ij jn s
    obtain ⟨W,hw,a,b⟩ := M.edge (side_edge T ij jn s) ij
    have eq := (M.disk.cell W hw).1 _ a _ b
    have ne : v i ≠ v j := fun z => ij.ne (M.distinct _ (ij.le.trans jn) _ jn z)
    exact (show 0 < dist (v i) (v j)^2 from sq_pos_of_pos (dist_pos.mpr ne)) |>.trans_eq
      (show distSq (D (v i)) (D (v j)) = _ from eq).symm
  rw [flipRight]
  exact neg_ne_zero.mpr pos.ne'

end UltrametricPotentials.Moments.Vary
