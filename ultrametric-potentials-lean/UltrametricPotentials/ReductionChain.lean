import FlatDiameter
/-! Changing the distinguished cut is free. Actual flips strictly decrease mass. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Reduce
open Intrinsic Perturb Vary
open scoped Classical
variable {α : Type} {Y : Type*} [MetricSpace Y] {p : α → Plane} {a b c d : α}
  {k t : ℝ} {f g : Plane → Y}
variable {A B C L R : Arm α} {S : Disk α} {Q : Rule α Y}

variable {T U : Disk α}

inductive Route (p : α → Plane) : Disk α → Disk α → Prop
  | stay (S : Disk α) : Route p S S
  | swap (S : Disk α) : Route p S S.swap
  | turn (a b c : α) (A B C : Arm α) : Route p (focus a b c A B C) (focus b c a B C A)
  | replace {a b c d : α} {L R B C : Arm α} {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1)
      (e : p c = point (p a) (p b) t)
      (drop : mass p (focus d c a (.fork R b B) C L) < mass p (focus a b c (.fork L d R) B C)) :
      Route p (focus a b c (.fork L d R) B C) (focus d c a (.fork R b B) C L)
  | trans {S T U} : Route p S T → Route p T U → Route p S U

theorem Route.preserve (h : Route p S T) : Solves p k Q S ↔ Solves p k Q T := by
  induction h with
  | stay => exact Iff.rfl
  | swap => exact solve_swap.symm
  | turn => exact solve_turn.symm
  | replace ht e _ => exact flip_iff ht e
  | trans _ _ u v => exact u.trans v

theorem Route.valid (h : Route p S T) : Valid p S → Valid p T := by
  induction h with
  | stay => exact id
  | swap => exact fun v => ⟨v.2,v.1⟩
  | @turn a b c _ _ _ =>
    rw [focus_valid,focus_valid,rotate (p a) (p b) (p c)]
    exact fun ⟨x,u,v,w⟩ => ⟨x,v,w,u⟩
  | replace ht e _ => exact flip_valid ht e
  | trans _ _ u v => exact v ∘ u

theorem Route.size (h : Route p S T) : T.size = S.size := by
  induction h with
  | stay => rfl
  | swap => exact Nat.add_comm _ _
  | turn => simp only [Disk.size,focus,Arm.size]; omega
  | replace => exact flip_size
  | trans _ _ u v => exact v.trans u

theorem Route.mass_le (h : Route p S T) : mass p T ≤ mass p S := by
  induction h with
  | stay => exact le_rfl
  | swap => exact (add_comm _ _).le
  | @turn a b c _ _ _ =>
    rw [focus_mass,focus_mass,rot_charge (p a) (p b) (p c)]
    exact le_of_eq (by ring)
  | replace _ _ d => exact d.le
  | trans _ _ u v => exact v.trans u

theorem arms_finite [Finite α] (n : ℕ) : {A : Arm α | A.size ≤ n}.Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton Arm.side).subset
    intro D h
    cases D <;> [skip; rename_i l a r]
    · rfl
    simp [Arm.size] at h
  | succ n ih =>
    have fin := (ih.prod ((Set.finite_univ (α:=α)).prod ih)).image
      (fun x => Arm.fork x.1 x.2.1 x.2.2)
    apply (fin.insert Arm.side).subset
    intro D h
    cases D <;> [skip; rename_i l a r]
    · exact .inl rfl
    change l.size + r.size + 1 ≤ n+1 at h
    exact .inr ⟨(l,a,r),⟨show l.size ≤ n by omega,Set.mem_univ _,show r.size ≤ n by omega⟩,rfl⟩

theorem disks_finite [Finite α] (n : ℕ) : {S : Disk α | S.size = n}.Finite := by
  have u := Set.finite_univ (α:=α)
  have f := arms_finite (α:=α) n
  apply ((u.prod (u.prod (f.prod f))).image
    (fun x => Disk.mk x.1 x.2.1 x.2.2.1 x.2.2.2)).subset
  intro S h
  change S.left.size + S.right.size = n at h
  exact ⟨(S.a,S.b,S.left,S.right),⟨Set.mem_univ _,Set.mem_univ _,
    show S.left.size ≤ n by omega,show S.right.size ≤ n by omega⟩,rfl⟩

theorem routes_finite [Finite α] (p : α → Plane) (S : Disk α) :
    {T | Route p S T}.Finite :=
  (disks_finite S.size).subset fun _ h => Route.size h

theorem minimum_route [Finite α] (p : α → Plane) (S : Disk α) :
    ∃ T, Route p S T ∧ ∀ U, Route p S U → mass p T ≤ mass p U :=
  by
    let H := routes_finite p S
    obtain ⟨y,h,m⟩ := H.toFinset.exists_min_image (mass p) ⟨S,H.mem_toFinset.mpr (.stay S)⟩
    exact ⟨y,H.mem_toFinset.mp h, fun U r => m U (H.mem_toFinset.mpr r)⟩

theorem no_infinite_flips [Finite α] (p : α → Plane) (z : ℕ → Disk α)
    (step : ∀ i, Route p (z i) (z (i+1))) (drop : ∀ i, mass p (z (i+1)) < mass p (z i)) :
    False := by
  have chain (i : ℕ) : Route p (z 0) (z i) := by
    induction i with
    | zero => exact .stay _
    | succ i ih => exact ih.trans (step i)
  have fin : (Set.range z).Finite := (routes_finite p (z 0)).subset (by rintro _ ⟨i,rfl⟩; exact chain i)
  have inj : Function.Injective z := by
    intro i j e
    exact (strictAnti_nat_of_succ_lt (f:=fun n => mass p (z n)) drop).injective (congrArg (mass p) e)
  exact (Set.infinite_range_of_injective inj) fin


end UltrametricPotentials.Moments.Reduce
