import MinimumContradiction

/-!
# Elementary first-order expansions at zero
The continuous extension of the difference quotient is recorded explicitly.
This lets us prove two-sided tangency and one-sided multiplier signs.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Vary
open Filter Topology Perturb

def Rate (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, ContinuousAt g 0 ∧ g 0 = b ∧ ∀ᶠ t in 𝓝 (0:ℝ), f t = a+t*g t

def Smooth (f : ℝ → ℝ) := ∃ b, Rate f (f 0) b
variable {f g : ℝ → ℝ} {a b c d : ℝ}

theorem rc (a : ℝ) : Rate (fun _ => a) a 0 :=
  ⟨fun _ => 0,continuousAt_const,rfl,Eventually.of_forall (by intro t; ring)⟩

theorem line (a b : ℝ) : Rate (fun t => a+t*b) a b :=
  ⟨fun _ => b,continuousAt_const,rfl,Eventually.of_forall (by intro t; rfl)⟩

namespace Rate
theorem at_zero (h : Rate f a b) : f 0 = a := by
  obtain ⟨_,_,_,e⟩ := h
  simpa only [zero_mul,add_zero] using e.self_of_nhds

theorem cont (h : Rate f a b) : ContinuousAt f 0 := by
  obtain ⟨v,hv,_,e⟩ := h
  exact ((continuousAt_const (y := a)).add (continuousAt_id.mul hv)).congr (e.mono fun _ h => h.symm)

theorem smooth (h : Rate f a b) : Smooth f := ⟨b,by rw [h.at_zero]; exact h⟩

theorem congr (h : Rate f a b) (e : f =ᶠ[𝓝 0] g) : Rate g a b := by
  obtain ⟨v,hv,z,k⟩ := h
  exact ⟨v,hv,z,(e.and k).mono fun _ u => u.1.symm.trans u.2⟩

theorem add (h : Rate f a b) (k : Rate g c d) : Rate (fun t => f t + g t) (a+c) (b+d) := by
  obtain ⟨u,hu,rfl,e⟩ := h
  obtain ⟨v,hv,rfl,m⟩ := k
  refine ⟨_,hu.add hv,rfl,(e.and m).mono ?_⟩
  intro t z
  dsimp only
  rw [z.1,z.2]; ring

theorem sub (h : Rate f a b) (k : Rate g c d) : Rate (fun t => f t - g t) (a-c) (b-d) := by
  obtain ⟨u,hu,rfl,e⟩ := h
  obtain ⟨v,hv,rfl,m⟩ := k
  refine ⟨_,hu.sub hv,rfl,(e.and m).mono ?_⟩
  intro t z
  dsimp only
  rw [z.1,z.2]; ring

theorem mul (h : Rate f a b) (k : Rate g c d) :
    Rate (fun t => f t*g t) (a*c) (b*c+a*d) := by
  have gc := k.cont
  have gz := k.at_zero
  obtain ⟨u,hu,rfl,e⟩ := h
  obtain ⟨v,hv,rfl,m⟩ := k
  refine ⟨_,(hu.mul gc).add ((continuousAt_const (y:=a)).mul hv),?_,(e.and m).mono ?_⟩
  · dsimp only; rw [gz]
  intro t z
  dsimp only
  rw [z.1,z.2]; ring

theorem scale (h : Rate f a b) (k : ℝ) : Rate (fun t => k*f t) (k*a) (k*b) := by
  simpa only [zero_mul,zero_add] using (rc k).mul h

theorem square (h : Rate f a b) : Rate (fun t => f t ^ 2) (a^2) (2*a*b) := by
  simp only [pow_two,show 2*a*b = b*a+a*b by ring]
  exact h.mul h

theorem div (h : Rate f a b) (k : Rate g c d) (pos : 0 < c) :
    Rate (fun t => f t/g t) (a/c) ((b-(a/c)*d)/c) := by
  have gc := k.cont
  have gz := k.at_zero
  have near := stays_pos gc (gz.symm ▸ pos)
  obtain ⟨u,hu,rfl,e⟩ := h
  obtain ⟨v,hv,rfl,m⟩ := k
  refine ⟨fun t => (u t - (a/c)*v t)/g t,
    (hu.sub ((continuousAt_const (y:=a/c)).mul hv)).div gc (gz.symm ▸ pos.ne'),
    by dsimp only; rw [gz],((e.and m).and near).mono ?_⟩
  intro t z
  dsimp only
  rw [div_eq_iff z.2.ne',add_mul,mul_assoc t,div_mul_cancel₀ _ z.2.ne',z.1.1,z.1.2,
      mul_add (a/c),div_mul_cancel₀ _ pos.ne']
  ring

theorem sqrt (h : Rate f a b) (pos : 0 < a) :
    Rate (fun t => Real.sqrt (f t)) (Real.sqrt a) (b/(2*Real.sqrt a)) := by
  have hc := h.cont
  have hz := h.at_zero
  have near := stays_pos hc (hz.symm ▸ pos)
  have root := Real.sqrt_pos_of_pos pos
  obtain ⟨u,hu,rfl,e⟩ := h
  refine ⟨fun t => u t / (Real.sqrt (f t)+Real.sqrt a),
    hu.div (hc.sqrt.add continuousAt_const) (by dsimp; rw [hz]; exact (add_pos root root).ne'),
    by dsimp only; rw [hz,two_mul],(e.and near).mono ?_⟩
  intro t z
  dsimp only
  have nz := (add_pos (Real.sqrt_pos_of_pos z.2) root).ne'
  apply mul_right_cancel₀ nz
  rw [add_mul,mul_assoc t,div_mul_cancel₀ _ nz]
  nlinarith only [Real.sq_sqrt z.2.le,Real.sq_sqrt pos.le,z.1]

theorem min_right (h : Rate f a b)
    (m : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → a ≤ f t) : 0 ≤ b := by
  obtain ⟨u,hu,z,e⟩ := h
  by_contra! neg
  have k := hu.eventually_lt (continuousAt_const (y := (0:ℝ))) (z.trans_lt neg)
  obtain ⟨δ,pos,H⟩ := small_interval ((e.and m).and k)
  have p := half_pos pos
  obtain ⟨⟨eq,le⟩,lt⟩ := H (δ/2) (by rw [abs_of_pos p]; exact half_lt_self pos)
  linarith only [eq,le p,mul_neg_of_pos_of_neg p lt]

theorem minimum (h : Rate f a b) (m : ∀ᶠ t in 𝓝 (0:ℝ), a ≤ f t) : b = 0 := by
  refine le_antisymm ?_ (h.min_right (m.mono fun _ z _ => z))
  obtain ⟨u,hu,z,e⟩ := h
  by_contra! pos
  obtain ⟨δ,hδ,H⟩ := small_interval ((e.and m).and (stays_pos hu (z.symm ▸ pos)))
  have p := half_pos hδ
  obtain ⟨⟨eq,le⟩,lt⟩ := H (-(δ/2)) (by rw [abs_neg,abs_of_pos p]; exact half_lt_self hδ)
  linarith only [eq,le,mul_neg_of_neg_of_pos (neg_lt_zero.mpr p) lt]

theorem unique (h : Rate f a b) (k : Rate f a d) : b = d := by
  have r := (h.sub k).minimum (Eventually.of_forall (by intro; simp))
  exact sub_eq_zero.mp r

theorem sum {ι : Type*} (S : Finset ι) {F : ι → ℝ → ℝ} {x y : ι → ℝ}
    (h : ∀ i ∈ S, Rate (F i) (x i) (y i)) :
    Rate (fun t => ∑ i ∈ S, F i t) (∑ i ∈ S, x i) (∑ i ∈ S, y i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using rc 0
  | @insert i S ne ih =>
    simp only [Finset.sum_insert ne]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end Rate

end UltrametricPotentials.Moments.Vary
