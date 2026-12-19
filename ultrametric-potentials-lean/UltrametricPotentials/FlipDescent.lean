import FlipCriterion
/-! Finite descent for a fixed placement and a fixed target line.
This does not assume or assert availability of a bend at every disk. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Reduce
open scoped Classical
variable {α : Type} {Y : Type*} [MetricSpace Y] {p : α → Plane} {a b c d : α}
  {i j : Plane} {k s t u : ℝ} {Q : Rule α Y} {L R B C : Arm α} {w : Plane → ℝ}

variable {S T U : Disk α}

/-- Reindexing the cut is free. Every actual replacement has positive defect. -/
inductive Steps (i j : Plane) (p : α → Plane) : Disk α → Disk α → Prop
  | stay (S : Disk α) : Steps i j p S S
  | swap (S : Disk α) : Steps i j p S S.swap
  | turn (a b c : α) (L B C : Arm α) :
      Steps i j p (focus a b c L B C) (focus b c a B C L)
  | replace {a b c d : α} {L R B C : Arm α}
      (pos : PairPos (p a) (p b) (p c) (p d))
      (g : 0 < defect (height i j) (p a) (p b) (p c) (p d)) :
      Steps i j p (focus a b c (.fork L d R) B C) (focus d c a (.fork R b B) C L)
  | trans {S T U} : Steps i j p S T → Steps i j p T U → Steps i j p S U

theorem Steps.size (r : Steps i j p S T) : T.size = S.size := by
  induction r with
  | stay => rfl
  | swap => exact Nat.add_comm _ _
  | turn => simp only [Disk.size,focus,Arm.size]; omega
  | replace => exact flip_size
  | trans _ _ x y => exact y.trans x

theorem Steps.positive (r : Steps i j p S T) : Positive p S → Positive p T := by
  induction r with
  | stay => exact id
  | swap => exact fun h => ⟨h.2,h.1⟩
  | @turn a b c _ _ _ =>
    rw [positive_focus,positive_focus,rotate (p a) (p b) (p c)]
    exact fun ⟨v,g,m,n⟩ => ⟨v,m,n,g⟩
  | replace pos g => exact flip_positive (convex_of_defect pos g)
  | trans _ _ x y => exact y ∘ x

theorem Steps.rim (r : Steps i j p S T) : List.IsRotated S.rim T.rim := by
  induction r with
  | stay => exact List.IsRotated.refl _
  | swap => exact List.isRotated_append
  | turn => exact (Reduce.Route.turn (p:=p) _ _ _ _ _ _).rim
  | replace => exact flip_rim _ _ _ _ _ _ _ _
  | trans _ _ x y => exact x.trans y

theorem Steps.preserve (r : Steps i j p S T) : Solves p k Q S ↔ Solves p k Q T := by
  induction r with
  | stay => exact Iff.rfl
  | swap => exact solve_swap.symm
  | turn => exact solve_turn.symm
  | replace pos g => exact flip_traces (convex_of_defect pos g)
  | trans _ _ x y => exact x.trans y

theorem Steps.monotone (r : Steps i j p S T) : phi (height i j) p T ≤ phi (height i j) p S := by
  induction r with
  | stay => exact le_rfl
  | swap => exact (phi_swap _ _ _).le
  | turn => exact (phi_turn _ _ _ _ _ _ _ _).le
  | replace pos g =>
    apply sub_nonneg.mp
    rw [phi_difference (convex_of_defect pos g)]
    exact (half_pos g).le
  | trans _ _ x y => exact y.trans x

theorem reachable_minimum [Finite α] (i j : Plane) (p : α → Plane) (S : Disk α) :
    ∃ T, Steps i j p S T ∧ ∀ U, Steps i j p S U → phi (height i j) p T ≤ phi (height i j) p U := by
  have f : {T | Steps i j p S T}.Finite := (disks_finite S.size).subset (fun _ h => Steps.size h)
  obtain ⟨z,h,m⟩ := f.toFinset.exists_min_image (phi (height i j) p)
    ⟨S,f.mem_toFinset.mpr (.stay _)⟩
  exact ⟨z,f.mem_toFinset.mp h,fun U r => m U (f.mem_toFinset.mpr r)⟩

theorem no_infinite_descent [Finite α] (i j : Plane) (p : α → Plane) (z : ℕ → Disk α)
    (r : ∀ n, Steps i j p (z n) (z (n+1)))
    (strict : ∀ n, phi (height i j) p (z (n+1)) < phi (height i j) p (z n)) : False := by
  have size (n : ℕ) : (z n).size = (z 0).size := by
    induction n with
    | zero => rfl
    | succ n ih => exact (r n).size.trans ih
  have fin : (Set.range z).Finite := (disks_finite (z 0).size).subset (by
    rintro _ ⟨n,rfl⟩; exact size n)
  have inj : Function.Injective z := fun _ _ eq =>
    (strictAnti_nat_of_succ_lt (f:=fun n => phi (height i j) p (z n)) strict).injective
      (congrArg (phi (height i j) p) eq)
  exact Set.infinite_range_of_injective inj fin

/-- Every reachable minimum precludes a downward bend at any exposed
pair reached by further allowed changes of cut. -/
theorem minimum_no_bend (pos : Positive p S)
    (min : ∀ U, Steps i j p S U → phi (height i j) p T ≤ phi (height i j) p U)
    (reach : Steps i j p T (focus a b c (.fork L d R) B C))
    (toMin : Steps i j p S T) :
    ¬ Downward i j (p a) (p b) (p c) (p d) s t u := by
  intro h
  have r := toMin.trans reach
  have p₀ := r.positive pos
  have g := h.strict (pair_positive p₀)
  have drop := (task_A_disk.{0} p₀ h).2.2.2.1
  exact (not_lt_of_ge (min _ (r.trans (.replace (pair_positive p₀) g))))
    (drop.trans_le reach.monotone)

end UltrametricPotentials.Moments.Flip
