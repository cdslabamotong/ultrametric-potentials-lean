import CutHistory

/-!
# Existence of the cut, including flat angles and exact vertex hits

The discrete exit is a boundary gap m,m+1 and a point of the corresponding
side. If the ray meets a corner r we take m = r-1. Before a putative
full turn can occur, the first spoke of nonpositive height triggers a cut.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments
open Set
variable {n : ℕ} {p : ℕ → Plane} {T : Triangulation p n} {l k r m : ℕ} {s : ℝ}

structure BoundaryCut (T : Triangulation p n) (m : ℕ) (s : ℝ) : Prop where
  bound : m < n
  forward : 0 < s
  side : torque p m (m+1) s = 0
  above : Above T m
  sign : ∀ {i j}, 0 < i → i ≤ m → m < j → Chord T i j → torque p i j s ≤ 0

theorem exit_exists {l r : ℕ} {s : ℝ} (h : History T l r s) (hit : Hit p l r s)
    (pos : 0 < s) (hl : 0 < l) (lr : l < r) (rn : r ≤ n) (up : Above T l) :
    ∃ m t, l ≤ m ∧ BoundaryCut T m t := by
  rcases hit.right.lt_or_eq with neg|zero
  · by_cases last : r = l+1
    · subst r
      exact ⟨l,s,le_rfl,by omega,pos,hit.line,up,fun hi il lj c =>
        h.later hi c il (by omega) _ le_rfl⟩
    obtain ⟨k,lk,kr,L,R,face⟩ := T.split h.edge (by omega)
    obtain ⟨sl,sr⟩ := branch hit neg face
    rcases le_or_gt (height p k) 0 with hk|hk
    · obtain ⟨t,st,new⟩ := next_hit hit.left hk sl
      exact exit_exists (h.left lk kr L R st new) new (pos.trans st) hl lk (by omega) up
    · obtain ⟨t,st,new⟩ := next_hit hk neg.le sr
      obtain ⟨m,w,km,b⟩ := exit_exists (h.right lk kr L R st new) new
        (pos.trans st) (by omega) kr rn (up.grow L hl hit.left.le hk.le)
      exact ⟨m,w,lk.le.trans km,b⟩
  · have endpt := hit.endpoint zero
    have cover := up.grow h.edge hl hit.left.le zero.ge
    refine ⟨r-1,s,by omega,by omega,pos,?_,fun i hi le => cover i hi (by omega),?_⟩
    · rw [show r-1+1 = r by omega,torque,endpt,repeatRight]
    intro i j hi im mj c
    by_cases il : i ≤ l
    · exact h.later hi c il (by omega) _ le_rfl
    rw [torque,endpt]
    rcases (show r ≤ j by omega).eq_or_lt with e|lt
    · subst j; simp
    exact (c.1.signs h.edge (by omega) (by omega) (Or.inr lt)).2.le
termination_by r-l
decreasing_by all_goals omega

/-- An included internal spoke k is strictly above the original side,
so the force from k to zero will have strictly negative moment.
This also works if the first offending spoke ends at the predecessor n. -/
theorem bad_spoke (bad : ∃ r, 1 < r ∧ r ≤ n ∧ T.edge 0 r ∧ height p r ≤ 0) :
    ∃ k m t, 1 < k ∧ k < n ∧ T.edge 0 k ∧ 0 < height p k ∧ k ≤ m ∧ BoundaryCut T m t := by
  classical
  let r := Nat.find bad
  obtain ⟨hr,rn,e,neg⟩ := Nat.find_spec bad
  change 1 < r at hr
  change r ≤ n at rn
  change T.edge 0 r at e
  change height p r ≤ 0 at neg
  have small (i : ℕ) (a : 1 < i) (b : i < r) (f : T.edge 0 i) : 0 < height p i := by
    by_contra! no
    exact (Nat.find_min bad b) ⟨a,b.le.trans rn,f,no⟩
  obtain ⟨k,hk,kr,L,R,f⟩ := T.split e (by omega)
  have big : 1 < k := by
    by_contra! no
    have eq : k = 1 := by omega
    rw [eq] at f
    exact (not_lt.mpr neg) f
  have a := small k big kr L
  have up := Above.fan L (fun i hi le edge => small i hi (le.trans_lt kr) edge)
  have dt : 0 < torque p k r 0 := by rw [torque,axis_zero,rotate (p 0)]; exact f
  obtain ⟨s,hs,hit⟩ := next_hit a neg dt
  have h := (History.start e).right hk kr L R hs hit
  obtain ⟨m,t,le,cut⟩ := exit_exists h hit hs hk kr rn up
  exact ⟨k,m,t,big,kr.trans_le rn,L,a,le,cut⟩

end UltrametricPotentials.Moments
