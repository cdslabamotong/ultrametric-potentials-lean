import FanTrigonometry

/-!
# From strict spoke signs to the sum of angles

At every partial step the preceding sum and the new face angle are both
less than a half turn. The new strict sign rules out the entire second
half turn. Nothing here reduces the total modulo a full turn.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments
open Set Intrinsic
variable {X : Type*} [MetricSpace X] {n i j : ℕ} {C : Finset X} {v : ℕ → X}
  {F : Finset (Set X)} {D : X → Plane} {T : Triangulation (D ∘ v) n} {σ : Moments.Table}

def ray (p : ℕ → Plane) (i : ℕ) := rel (p 0) (p i)

theorem det_ray (p : ℕ → Plane) (i j : ℕ) :
    det (ray p i) (ray p j) = area (p 0) (p i) (p j) := rfl

def sector (g : AngleScale) (p : ℕ → Plane) (i j : ℕ) : ℝ :=
  faceAngle g (ray p i) (ray p j)

def partialAngle (g : AngleScale) {p : ℕ → Plane} (S : Triangulation p n) (r : ℕ) :=
  total S (sector g p) r

theorem partial_sum (g : AngleScale) (M : Indexed D C F v T)
    (signs : ∀ i, 1 < i → i ≤ n → T.edge 0 i → 0 < height (D ∘ v) i)
    {r : ℕ} (big : 1 < r) (edge : T.edge 0 r) :
    partialAngle g T r ∈ Ioo (0:ℝ) g.half ∧
    Direction g (ray (D ∘ v) 1) (ray (D ∘ v) r) (partialAngle g T r) := by
  obtain ⟨k,last,face⟩ := M.last_face edge big
  have detpos : 0 < det (ray (D ∘ v) k) (ray (D ∘ v) r) := face
  have spec := faceAngle_spec g detpos
  have eq : partialAngle g T r = partialAngle g T k + sector g (D ∘ v) k r :=
    last.total (sector g (D ∘ v))
  rw [eq]
  rcases (show 1 ≤ k from last.1).eq_or_lt with one|hi
  · subst k
    have e : partialAngle g T 1 = 0 := by simp [partialAngle,total,first_fan]
    rw [e,zero_add]; exact spec
  · have prev := partial_sum g M signs hi last.2.2.1
    have pos : 0 < det (ray (D ∘ v) 1) (ray (D ∘ v) r) :=
      signs r big (M.bound edge) edge
    exact ⟨add_under_half prev.2 spec.2 prev.1 spec.1 pos,prev.2.add spec.2⟩
termination_by r
decreasing_by exact last.2.1

theorem no_wrapping (g : AngleScale) (M : Indexed D C F v T)
    (bal : Equilibrium (D ∘ v) n σ) (law : DiagonalLaw C v n σ)
    (size : 2 ≤ n) :
    partialAngle g T n ∈ Ioo (0:ℝ) g.half ∧
    partialAngle g T n = sector g (D ∘ v) 1 n := by
  have signs := intrinsic_moments M bal law
  have all := partial_sum g M signs size T.root
  have h : 0 < det (ray (D ∘ v) 1) (ray (D ∘ v) n) :=
    signs n size le_rfl T.root
  have minor := faceAngle_spec g h
  exact ⟨all.1,all.2.unique minor.2 ⟨all.1.1.le,all.1.2.le⟩
    ⟨minor.1.1.le,minor.1.2.le⟩⟩

theorem all_angles (g : AngleScale) (M : Indexed D C F v T)
    (size : 2 ≤ n) (bal : Equilibrium (D ∘ v) n σ) (law : DiagonalLaw C v n σ)
    (a : ℕ) (ha : a ≤ n) :
    partialAngle g (M.reroot size a ha) n ∈ Ioo (0:ℝ) g.half ∧
    partialAngle g (M.reroot size a ha) n = sector g (D ∘ v ∘ shift n a) 1 n :=
  no_wrapping g (M.reindexed size a ha) (bal.shifted ha) (law.shifted bal ha) size

end UltrametricPotentials.Moments
