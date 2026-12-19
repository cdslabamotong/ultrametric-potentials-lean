import LiftPlane

/-! Break cocircular ties by moving heights only. Strict violations of
any proposed supporting triangle must remain violations. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Delaunay
open Moments EligibleGraph Finset
open scoped Classical

variable {n : ℕ} {p : Sites n} {h w : Fin n → ℝ} {i j k l : Fin n}
  {f g : Plane → ℝ} {X : Plane} {S T : Set (Fin n)}
open Filter Topology

abbrev Test (n : ℕ) := Fin n × Fin n × Fin n × Fin n

def gap (p : Sites n) (w : Fin n → ℝ) (q : Test n) : ℝ :=
  w q.2.2.2 - sheet p w q.1 q.2.1 q.2.2.1 (p q.2.2.2)

def external (q : Test n) : Prop :=
  q.2.2.2 ∉ ({q.1,q.2.1,q.2.2.1} : Set (Fin n))

def Refines (p : Sites n) (h w : Fin n → ℝ) : Prop :=
  ∀ q, gap p h q < 0 → gap p w q < 0

def Generic (p : Sites n) (w : Fin n → ℝ) : Prop :=
  ∀ q, external q → gap p w q ≠ 0

/-- Raise one height by t. -/
def bump (w : Fin n → ℝ) (l : Fin n) (t : ℝ) (a : Fin n) : ℝ :=
  w a + if a = l then t else 0

theorem bump_zero (w : Fin n → ℝ) (l : Fin n) : bump w l 0 = w := by
  funext x
  simp [bump]

theorem gap_bump (p : Sites n) (w : Fin n → ℝ) {q : Test n}
    (ex : external q) (t : ℝ) : gap p (bump w q.2.2.2 t) q = gap p w q + t := by
  obtain ⟨i,j,k,l⟩ := q
  simp only [external,Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at ex
  simp [gap,sheet,bump,Ne.symm ex.1,Ne.symm ex.2.1,Ne.symm ex.2.2]
  ring

theorem gap_continuous (p : Sites n) (w : Fin n → ℝ) (l : Fin n) (q : Test n) :
    Continuous (fun t => gap p (bump w l t) q) := by
  have u (i : Fin n) : Continuous (fun t => bump w l t i) := by
    by_cases e : i = l
    · simp only [bump,if_pos e]
      exact continuous_const.add continuous_id
    simp only [bump,if_neg e]
    exact continuous_const
  unfold gap sheet
  exact (u _).sub ((((continuous_const.mul (u _)).add
    (continuous_const.mul (u _))).add (continuous_const.mul (u _))).div_const _)

theorem small_bump (p : Sites n) (w : Fin n → ℝ) (l : Fin n) :
    ∃ t : ℝ, 0 < t ∧ Refines p w (bump w l t) ∧
      ∀ q, gap p w q ≠ 0 → gap p (bump w l t) q ≠ 0 := by
  have keep : ∀ᶠ t in 𝓝 (0:ℝ), ∀ q,
      (gap p w q < 0 → gap p (bump w l t) q < 0) ∧
      (gap p w q ≠ 0 → gap p (bump w l t) q ≠ 0) := by
    apply eventually_all.mpr
    intro q
    have c := (gap_continuous p w l q).continuousAt (x := (0:ℝ))
    apply Eventually.and
    · by_cases d : gap p w q < 0
      · have lt := c.eventually_lt (continuousAt_const (y := (0:ℝ)))
          (by simpa only [bump_zero] using d)
        exact lt.mono (fun _ ht _ => ht)
      exact Eventually.of_forall (fun _ hu => (d hu).elim)
    by_cases d : gap p w q ≠ 0
    · have ne := c.eventually_ne (y := (0:ℝ)) (by simpa only [bump_zero] using d)
      exact ne.mono (fun _ ht _ => ht)
    exact Eventually.of_forall (fun _ hu => (d hu).elim)
  have a := keep.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  obtain ⟨t,ht,v⟩ := (Eventually.and (eventually_mem_nhdsWithin) a).exists
  exact ⟨t,ht,fun q => (v q).1,fun q => (v q).2⟩

theorem refine_finite (p : Sites n) (h : Fin n → ℝ) (U : Finset (Test n)) :
    ∃ w, Refines p h w ∧ ∀ q ∈ U, external q → gap p w q ≠ 0 := by
  induction U using Finset.induction_on with
  | empty => exact ⟨h,fun _ d => d,by simp⟩
  | @insert q U _ ih =>
    obtain ⟨w,r,g⟩ := ih
    obtain ⟨t,ht,r',keep⟩ := small_bump p w q.2.2.2
    refine ⟨bump w q.2.2.2 t,fun a d => r' a (r a d),?_⟩
    intro a ha ext
    rcases mem_insert.mp ha with rfl|m
    · by_cases e : gap p w a = 0
      · rw [gap_bump p w ext,e,zero_add]
        exact ht.ne'
      exact keep a e
    exact keep a (g a m ext)

theorem generic_refinement (p : Sites n) (h : Fin n → ℝ) :
    ∃ w, Refines p h w ∧ Generic p w := by
  obtain ⟨w,r,g⟩ := refine_finite p h univ
  exact ⟨w,r,fun q => g q (mem_univ q)⟩

theorem Refines.original (r : Refines p h w) (u : Below p w (sheet p w i j k)) :
    Below p h (sheet p h i j k) := by
  intro a
  by_contra! d
  exact not_lt_of_ge (sub_nonneg.mpr (u a)) (r (i,j,k,a) (sub_neg.mpr d))

theorem Generic.strict (g : Generic p w) (u : Below p w (sheet p w i j k))
    (a : l ∉ ({i,j,k} : Set (Fin n))) : sheet p w i j k (p l) < w l :=
  lt_of_le_of_ne (u l) (fun e => g (i,j,k,l) a (sub_eq_zero.mpr e.symm))

end UltrametricPotentials.Delaunay
