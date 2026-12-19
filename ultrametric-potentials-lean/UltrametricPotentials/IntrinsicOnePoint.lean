import RadialSource
import CommonDescent

/-!
# The finite one-point intersection theorem

All constraints are indexed by the original finite set. Points away from
the prescribed set can be on the boundary. No density argument is needed.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Intrinsic
open Set

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {x : X}
  {A C : Finset X} {v : X → Plane} {g : X → Y} {y : Y} {L : ℝ}

def ShortOn (A : Set X) (g : X → Y) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, dist (g i) (g j) ≤ dist i j

theorem active_free (lip : ShortOn (↑A) g) (big : 1 < L)
    (bounds : ∀ i ∈ A, dist y (g i) ≤ L*dist x i)
    {i : X} (hi : i ∈ A) (e : dist y (g i) = L*dist x i) : Ray x A i := by
  refine ⟨hi,?_⟩
  intro j hj ne
  by_contra! le
  have pos : 0 < L := zero_lt_one.trans big
  linarith only [mul_le_mul_of_nonneg_left le pos.le,dist_triangle y (g j) (g i),
    bounds j hj,lip j hj i hi,e,mul_lt_mul_of_pos_right big (dist_pos.mpr ne)]

/-- An oversized common dilation with at least one active constraint can
always be improved, simultaneously and strictly on the whole finite set. -/
theorem improve (F : CAT X) (G : CAT Y) (d : Development v C) (sub : C ⊆ A)
    (h0 : v x = (0,0)) (hx : x ∉ A) (lip : ShortOn (↑A) g) (big : 1 < L)
    (bounds : ∀ i ∈ A, dist y (g i) ≤ L*dist x i)
    (att : ∃ i ∈ A, dist y (g i) = L*dist x i) :
    ∃ p : Y, ∀ i ∈ A, dist p (g i) < L*dist x i := by
  classical
  have hL := zero_lt_one.trans big
  let B := A.filter fun i => dist y (g i) = L*dist x i
  have act (i : X) : i ∈ B ↔ i ∈ A ∧ dist y (g i) = L*dist x i := Finset.mem_filter
  obtain ⟨a,ha,ea⟩ := att
  have ne : B.Nonempty := ⟨a,(act a).mpr ⟨ha,ea⟩⟩
  let V (i : X) := scale L (v i)
  have rad : Radial A V (Ray x A) (Straight v) :=
    (radial_source F d sub h0 hx).scale_up hL
  have vis (i : X) (hi : Ray x A i) : sq (V i) = (L*dist x i)^2 := by
    rw [show V i = scale L (v i) from rfl,sq_scale,
      (hi.straight d sub).radius h0,mul_pow]
  have free (i : X) (hi : i ∈ B) : Ray x A i :=
    active_free lip big bounds ((act i).mp hi).1 ((act i).mp hi).2
  have radii : ∀ i, Ray x A i → dist y (g i)^2 ≤ sq (V i) := by
    intro i hi
    rw [vis _ hi]
    exact (sq_le_sq₀ dist_nonneg (mul_nonneg hL.le dist_nonneg)).mpr (bounds i hi.1)
  have strict : ∀ i j, Ray x A i → Ray x A j → i ≠ j → Straight v i j →
      dist (g i) (g j)^2 < distSq (V i) (V j) := by
    intro i j hi hj nij line
    unfold V
    rw [dist_scale,show distSq (v i) (v j) = _ from line,← mul_pow]
    apply (sq_lt_sq₀ dist_nonneg (mul_nonneg hL.le dist_nonneg)).mpr
    exact (lip i hi.1 j hj.1).trans_lt (lt_mul_of_one_lt_left (dist_pos.mpr nij) big)
  have eq : ∀ i ∈ B, dist y (g i)^2 = sq (V i) := by
    intro i hi
    rw [vis _ (free _ hi), ((act i).mp hi).2]
  have pos : ∀ i ∈ B, 0 < sq (V i) := by
    intro i hi
    rw [vis _ (free _ hi)]
    exact sq_pos_of_pos (mul_pos hL (dist_pos.mpr (fun e => hx (e.symm ▸ (free i hi).1))))
  have con : StrictRays G V g y B := fun i hi j hj ij =>
    active_comparison G rad radii strict (free _ hi) (free _ hj) ij (eq _ hi) (eq _ hj)
  obtain ⟨z,hz⟩ := strict_descent G ne con eq pos
  have lift : ∀ i ∈ A, dist y (g i)^2 ≤ (L*dist x i)^2 :=
    fun i hi => (sq_le_sq₀ dist_nonneg (mul_nonneg hL.le dist_nonneg)).mpr (bounds i hi)
  have step : ∀ i ∈ A, dist y (g i)^2 = (L*dist x i)^2 → dist z (g i)^2 < (L*dist x i)^2 := by
    intro i hi ei
    have ha' := (act i).mpr ⟨hi,(sq_eq_sq₀ dist_nonneg (mul_nonneg hL.le dist_nonneg)).mp ei⟩
    rw [← vis _ (free _ ha')]
    exact hz _ ha'
  obtain ⟨p,hp⟩ := restore_slack G lift step
  exact ⟨p,fun i hi => (sq_lt_sq₀ dist_nonneg (mul_nonneg hL.le dist_nonneg)).mp (hp i hi)⟩

theorem continuous_maximum {I : Type*} (S : Finset I) (hne : S.Nonempty)
    (f : I → Y → ℝ) (hc : ∀ i, Continuous (f i)) :
    Continuous (fun p => S.sup' hne (fun i => f i p)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hne
  | @insert i S hi ih =>
    by_cases e : S.Nonempty
    · simp only [Finset.sup'_insert e]
      exact (hc i).max (ih e)
    · have hS := Finset.not_nonempty_iff_eq_empty.mp e
      subst S
      simpa using hc i

theorem one_point [CompactSpace Y] [Nonempty Y] (F : CAT X) (G : CAT Y)
    (d : Development v C) (sub : C ⊆ A) (hx : x ∉ A) (lip : ShortOn (↑A) g) :
    ∃ p : Y, ∀ i ∈ A, dist p (g i) ≤ dist x i := by
  classical
  by_cases ne : A.Nonempty
  · have pos (i : X) (hi : i ∈ A) : 0 < dist x i :=
      dist_pos.mpr (fun e => hx (e.symm ▸ hi))
    let ratio (i : X) (p : Y) := dist p (g i) / dist x i
    let m (p : Y) := A.sup' ne (fun i => ratio i p)
    have cont : Continuous m := continuous_maximum A ne ratio
      (fun i => (continuous_id.dist continuous_const).div_const _)
    obtain ⟨y,_,opt⟩ := isCompact_univ.exists_isMinOn univ_nonempty cont.continuousOn
    have bounds (i : X) (hi : i ∈ A) : dist y (g i) ≤ m y * dist x i :=
      (div_le_iff₀ (pos i hi)).mp (Finset.le_sup' (fun j => ratio j y) hi)
    by_cases le : m y ≤ 1
    · exact ⟨y,fun i hi => (bounds i hi).trans (mul_le_of_le_one_left dist_nonneg le)⟩
    obtain ⟨i,hi,e⟩ := Finset.exists_mem_eq_sup' ne (fun j => ratio j y)
    have att : ∃ i ∈ A, dist y (g i) = m y * dist x i :=
      ⟨i,hi,(div_eq_iff (pos i hi).ne').mp e.symm⟩
    obtain ⟨p,hp⟩ := improve F G (d.shift x) sub (by simp [rel]) hx lip
      (lt_of_not_ge le) bounds att
    have better : m p < m y := (Finset.sup'_lt_iff ne).mpr fun j hj =>
      (div_lt_iff₀ (pos j hj)).mpr (hp j hj)
    exact (not_lt.mpr (show m y ≤ m p from opt (mem_univ p)) better).elim
  · exact ⟨Classical.arbitrary Y,fun i hi => (ne ⟨i,hi⟩).elim⟩

end UltrametricPotentials.Intrinsic
