import TreeAssembly

/-! Propagation on a straight segment through a finite closed cover.
This avoids choosing a subdivision or imposing generic intersection
conditions on the segment. -/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Hull
open Delaunay Dual Assembly Finset
open scoped Classical
open Moments.Reduce Moments.Flip Moments.Collapse Moments.Present
open Moments.Perturb Moments.Vary
variable {n : ℕ} {p : Sites n} {b : Table n} {F : Finset (Set (Fin n))}
  {A B C : Face F} {i j k : Fin n} {U : Finset (Face F)}
  {s t : ℕ} {r : ℝ} {x y z : Plane} {I J : Finset ℕ} {v w : Node}

variable {α : Type*} [Finite α] {C : α → Set ℝ}

/-- A closure point is in some member of the cover meeting the set.
Only the finite closed union of the members meeting the set is used. -/
theorem touching_member (cl : ∀ i, IsClosed (C i))
    {S : Set ℝ} (cover : ∀ t ∈ S, ∃ i, t ∈ C i) (h : r ∈ closure S) :
    ∃ i, r ∈ C i ∧ ∃ t ∈ S, t ∈ C i := by
  let J : Set α := {i | ∃ t ∈ S, t ∈ C i}
  have sub : S ⊆ ⋃ i ∈ J, C i := by
    intro t ht
    obtain ⟨i,hi⟩ := cover t ht
    exact Set.mem_iUnion₂.mpr ⟨i,⟨t,ht,hi⟩,hi⟩
  have q := closure_minimal sub (J.toFinite.isClosed_biUnion (fun i _ => cl i)) h
  obtain ⟨i,g,d⟩ := Set.mem_iUnion₂.mp q
  exact ⟨i,d,g⟩

/-- Starting at zero, an estimate that can be passed between ordered
points of any one member of a finite closed cover reaches one. -/
theorem propagate (cl : ∀ i, IsClosed (C i))
    (cover : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ i, t ∈ C i) (P : ℝ → Prop)
    (base : P 0) (step : ∀ i s t, 0 ≤ s → s ≤ t → t ≤ 1 →
      s ∈ C i → t ∈ C i → P s → P t) : P 1 := by
  let S := {s ∈ Set.Icc (0:ℝ) 1 | P s}
  have zero : (0:ℝ) ∈ S := ⟨⟨le_rfl,zero_le_one⟩,base⟩
  have ne : S.Nonempty := ⟨0,zero⟩
  have bdd : BddAbove S := ⟨1,fun _ h => h.1.2⟩
  let u := sSup S
  have lo : 0 ≤ u := le_csSup bdd zero
  have hi : u ≤ 1 := csSup_le ne (fun _ h => h.1.2)
  have good : P u := by
    obtain ⟨i,h,t,m,q⟩ := touching_member cl (S:=S) (fun t a => cover t a.1)
      (csSup_mem_closure ne bdd)
    exact step i t u m.1.1 (le_csSup bdd m) hi q h m.2
  rcases hi.eq_or_lt with eq|lt
  · exact eq ▸ good
  have here : u ∈ closure (Set.Ioc u 1) := by
    rw [closure_Ioc lt.ne]
    exact ⟨le_rfl,hi⟩
  obtain ⟨i,h,t,⟨d,e⟩,q⟩ := touching_member cl (S:=Set.Ioc u 1)
    (fun t m => cover t ⟨lo.trans m.1.le,m.2⟩) here
  have m : t ∈ S := ⟨⟨lo.trans d.le,e⟩,step i u t lo d.le e h q good⟩
  exact (not_lt_of_ge (show t ≤ u from le_csSup bdd m) d).elim

theorem parameter_length (x y : Plane) {u v : ℝ} (h : u ≤ v) :
    euclidean (interpolate x y u) (interpolate x y v) = (v-u) * euclidean x y := by
  rw [← site_length,← site_length]
  exact segment_length x y h

theorem continuous_parameter (x y : Plane) : Continuous (interpolate x y) := by
  unfold interpolate
  fun_prop

theorem segment_bound (hn : 2 ≤ n) (b : Table n) (φ : Coordinates n)
    (K : ℝ) (cells : α → Set Plane) (cl : ∀ i, IsClosed (cells i))
    (cover : ∀ z ∈ segment ℝ x y, ∃ i, z ∈ cells i)
    (local_bound : ∀ i u v, u ∈ cells i → v ∈ cells i →
      cutNorm b (φ u - φ v) ≤ K * euclidean u v) :
    cutNorm b (φ x - φ y) ≤ K * euclidean x y := by
  let C : α → Set ℝ := fun i => interpolate x y ⁻¹' cells i
  have cv : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ i, t ∈ C i :=
    fun t ht => cover _ (EligibleGraph.mem_segment_iff.mpr ⟨t,ht,rfl⟩)
  let P : ℝ → Prop := fun t =>
    cutNorm b (φ x - φ (interpolate x y t)) ≤ K * (t * euclidean x y)
  have start : P 0 := by
    obtain ⟨i,h⟩ := cover x (left_mem_segment ℝ x y)
    have e : euclidean x x = 0 := by rw [← site_length]; simp [length,distSq]
    simpa [P,interpolate,e] using local_bound i x x h h
  suffices P 1 by simpa [P,interpolate] using this
  apply propagate (C:=C) (fun i => (cl i).preimage (continuous_parameter x y)) cv P start
  intro i s t _ st _ hs ht ok
  have seg := local_bound i (interpolate x y s) (interpolate x y t) hs ht
  rw [parameter_length x y st] at seg
  unfold P at ok ⊢
  let z := interpolate x y s
  let w := interpolate x y t
  calc
    _ = cutNorm b ((φ x - φ z) + (φ z - φ w)) := by rw [sub_add_sub_cancel]
    _ ≤ _ := cutNorm_triangle hn b _ _
    _ ≤ _ := add_le_add ok seg
    _ = _ := by ring

end UltrametricPotentials.Hull
