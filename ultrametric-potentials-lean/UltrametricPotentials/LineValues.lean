import LineCover

/-! Define one field of probability coordinates on the union of
eligible segments. Agreement uses the E1 intersection theorem and
also covers opposite parametrizations of one unordered pair. -/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Collinear
open Delaunay EligibleGraph Hull Finset
open Moments.Flip
open scoped Classical

variable {n : ℕ} {p : Sites n} {b : Table n} {φ : Coordinates n}
  {i j k l : Fin n} {x y z : Plane} {s t r : ℝ}

variable {v w : Weights n}

def Value (p : Sites n) (b : Table n) (x : Plane) (v : Weights n) : Prop :=
  ∃ i j, Eligible p b i j ∧ ∃ t ∈ Set.Icc (0:ℝ) 1,
    interpolate (p i) (p j) t = x ∧ lineWeights i j t = v

theorem Value.at_site (h : Value p b (p k) v) (hp : Function.Injective p)
    (hb : IsBottleneck p b) : v = vertex k := by
  obtain ⟨i,j,e,t,ht,d,rfl⟩ := h
  have m := (empty_diameter hp hb e).site_iff k
  have inj := parameter_inj (hp.ne e.1)
  rcases m.mp (mem_segment_iff.mpr ⟨t,ht,d⟩) with rfl|rfl
  · have z : t = 0 := inj (d.trans (by simp [interpolate]))
    funext a
    simp [lineWeights,z]
  have z : t = 1 := inj (d.trans (by simp [interpolate]))
  funext a
  simp [lineWeights,z]

theorem same_pair (eq : ({i,j} : Finset (Fin n)) = {k,l}) (ne : i ≠ j) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have a : i ∈ ({k,l} : Finset (Fin n)) := by rw [← eq]; simp
  have d : j ∈ ({k,l} : Finset (Fin n)) := by rw [← eq]; simp
  simp only [mem_insert,mem_singleton] at a d
  rcases a with a|a <;> rcases d with d|d
  · exact (ne (a.trans d.symm)).elim
  · exact .inl ⟨a,d⟩
  · exact .inr ⟨a,d⟩
  exact (ne (a.trans d.symm)).elim

theorem Value.unique (h : Value p b x v) (g : Value p b x w) (hp : Function.Injective p)
    (hb : IsBottleneck p b) : v = w := by
  by_cases site : ∃ a, p a = x
  · obtain ⟨a,rfl⟩ := site
    exact (h.at_site hp hb).trans (g.at_site hp hb).symm
  obtain ⟨i,j,e,t,ht,d,rfl⟩ := h
  obtain ⟨k,l,f,s,hs,q,rfl⟩ := g
  have eq : ({i,j} : Finset (Fin n)) = {k,l} := by
    by_contra diff
    have m : x ∈ segment ℝ (p i) (p j) ∩ segment ℝ (p k) (p l) :=
      ⟨mem_segment_iff.mpr ⟨t,ht,d⟩,mem_segment_iff.mpr ⟨s,hs,q⟩⟩
    rw [eligible_intersection hp hb e f diff] at m
    obtain ⟨a,_,u⟩ := m
    exact site ⟨a,u⟩
  have inj := parameter_inj (hp.ne e.1)
  rcases same_pair eq e.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [inj (d.trans q.symm)]
  rw [← reverse_parameter] at q
  rw [inj (d.trans q.symm),reverse_line]

theorem Value.probability (h : Value p b x v) :
    (∀ k, 0 ≤ v k) ∧ ∑ k, v k = 1 := by
  obtain ⟨i,j,_,t,ht,_,rfl⟩ := h
  have l := ht.1
  have d := sub_nonneg.mpr ht.2
  have nn (i k : Fin n) : 0 ≤ vertex i k := by unfold vertex; split <;> norm_num
  refine ⟨fun k => add_nonneg (mul_nonneg d (nn i k)) (mul_nonneg l (nn j k)),?_⟩
  simp only [lineWeights,sum_add_distrib,← mul_sum]
  simp [vertex]

/-- The default value is used only off the union of eligible segments.
The final map will be composed with the nearest-point projection. -/
def affine (p : Sites n) (b : Table n) (x : Plane) : Weights n :=
  if h : ∃ v, Value p b x v then h.choose else 0

theorem Value.read (h : Value p b x v) (hp : Function.Injective p)
    (hb : IsBottleneck p b) : affine p b x = v := by
  have ex : ∃ w, Value p b x w := ⟨v,h⟩
  rw [affine,dif_pos ex]
  exact ex.choose_spec.unique h hp hb

theorem affine_trace (hp : Function.Injective p) (hb : IsBottleneck p b)
    (e : Eligible p b i j) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    affine p b (interpolate (p i) (p j) t) = lineWeights i j t :=
  Value.read ⟨i,j,e,t,ht,rfl,rfl⟩ hp hb

theorem affine_value (hn : 2 ≤ n) (hp : Function.Injective p)
    (h : ¬ Spans p) (hb : IsBottleneck p b) (m : x ∈ region p) :
    Value p b x (affine p b x) := by
  obtain ⟨i,j,e,d⟩ := eligible_cover hn hp h hb m
  obtain ⟨t,ht,rfl⟩ := mem_segment_iff.mp d
  exact ⟨i,j,e,t,ht,rfl,(affine_trace hp hb e ht).symm⟩

end UltrametricPotentials.Collinear
