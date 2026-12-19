import SideMultipliers
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Vary
open Intrinsic Perturb Filter Topology Finset
open scoped Classical
variable {X : Type*} [MetricSpace X] {n i j : ℕ}
  {D E U : X → Plane} {C : Finset X} {F : Finset (Set X)} {v : ℕ → X}
  {T : Triangulation (D ∘ v) n} {a b c : X} {s r : ℝ}

theorem assembly {A : Set X} (tree : Assembly F A) (P : X → X → Prop)
    (leaf : ∀ W ∈ F, ∀ a ∈ W, ∀ b ∈ W, P a b)
    (cross : ∀ a c b, dist a b = dist a c + dist c b → P a c → P c b → P a b) :
    ∀ a ∈ A, ∀ b ∈ A, P a b := by
  induction tree with
  | face f => exact leaf _ f
  | glue _ _ h l r =>
    rintro a (ha|ha) b (hb|hb)
    · exact l a ha b hb
    · obtain ⟨c,hc,e⟩ := h.cross a ha b hb
      exact cross _ _ _ e (l a ha c hc.1) (r c hc.2 b hb)
    · obtain ⟨c,hc,e⟩ := h.symm.cross a ha b hb
      exact cross _ _ _ e (r a ha c hc.1) (l c hc.2 b hb)
    · exact r a ha b hb

inductive Path (F : Finset (Set X)) (E : X → Plane) (a : X) : X → ℝ → Prop
  | start : Path F E a a 0
  | step {x y : X} {l : ℝ} {W : Set X} : Path F E a x l →
      W ∈ F → x ∈ W → y ∈ W → Path F E a y (l + length (E x) (E y))

def travel (F : Finset (Set X)) (E : X → Plane) (a b : X) :=
  sInf {r | Path F E a b r}

omit [MetricSpace X] in
theorem Path.lower (w : Path F E a b s) : length (E a) (E b) ≤ s := by
  induction w with
  | start => simp [length,distSq]
  | @step x y _ _ _ _ _ _ ih =>
    exact (triangle_length _ (E x) _).trans (add_le_add ih le_rfl)

omit [MetricSpace X] in
theorem Path.append (w : Path F E a b s) (z : Path F E b c r) :
    Path F E a c (s+r) := by
  induction z with
  | start => rw [add_zero]; exact w
  | step _ h k l ih => rw [← add_assoc]; exact ih.step h k l

omit [MetricSpace X] in
theorem oneStep (E : X → Plane) {W : Set X} (f : W ∈ F) (x : a ∈ W) (y : b ∈ W) :
    Path F E a b (length (E a) (E b)) := by
  simpa only [zero_add] using (Path.start (E := E) (a := a)).step f x y

omit [MetricSpace X] in
theorem Path.bound (w : Path F E a b s) : travel F E a b ≤ s :=
  csInf_le (s := {l | Path F E a b l}) ⟨length (E a) (E b),fun _ h => Path.lower h⟩ w

omit [MetricSpace X] in
theorem sameCell (E : X → Plane) {W : Set X} (f : W ∈ F) (x : a ∈ W) (y : b ∈ W) :
    travel F E a b = length (E a) (E b) :=
  le_antisymm (oneStep E f x y).bound
    (le_csInf ⟨_,oneStep E f x y⟩ (fun _ h => Path.lower h))

theorem reachable (tree : Assembly F Set.univ) (E : X → Plane) (a b : X) :
    {s | Path F E a b s}.Nonempty :=
  assembly tree (fun x y => ∃ s, Path F E x y s)
    (fun _ f _ x _ y => ⟨_,oneStep E f x y⟩)
    (fun _ _ _ _ ⟨_,h⟩ ⟨_,k⟩ => ⟨_,h.append k⟩) a trivial b trivial

theorem travel_pos (tree : Assembly F Set.univ) (E : X → Plane) (a b : X) :
    0 ≤ travel F E a b :=
  le_csInf (reachable tree E a b) fun _ h => (Real.sqrt_nonneg _).trans (Path.lower h)

/-- The error budget is charged once per distinct cell, even on long walks.
The extra invariant reaches any point of each previously visited cell. -/
theorem Path.loss (w : Path F E a b s) {δ : ℝ} (pos : 0 ≤ δ)
    (loss : ∀ W ∈ F, ∀ x ∈ W, ∀ y ∈ W, dist x y ≤ length (E x) (E y) + δ) :
    ∃ S : Finset (Set X), S ⊆ F ∧ dist a b ≤ s + S.card*δ ∧
      ∀ W ∈ S, ∀ z ∈ W, dist a z ≤ s + length (E b) (E z) + S.card*δ := by
  induction w with
  | start => exact ⟨∅,by simp⟩
  | @step x y l W _ hf hx hy ih =>
    obtain ⟨S,sub,old,seen⟩ := ih
    have keep (V) (hv : V ∈ S) (z) (hz : z ∈ V) :
        dist a z ≤ l + length (E x) (E y) + length (E y) (E z) + S.card*δ := by
      linarith only [seen V hv z hz,triangle_length (E x) (E y) (E z)]
    by_cases used : W ∈ S
    · exact ⟨S,sub,seen W used y hy,keep⟩
    refine ⟨insert W S,insert_subset hf sub,?_,?_⟩
    · rw [card_insert_of_not_mem used,Nat.cast_add,Nat.cast_one]
      linarith only [old,loss W hf x hx y hy,dist_triangle a x y]
    intro V hv z hz
    rw [card_insert_of_not_mem used,Nat.cast_add,Nat.cast_one]
    rcases mem_insert.mp hv with rfl|m
    · linarith only [old,loss V hf x hx z hz,dist_triangle a x z,triangle_length (E x) (E y) (E z)]
    · linarith only [pos,keep V m z hz]

theorem travel_lower (tree : Assembly F Set.univ) {δ : ℝ} (pos : 0 ≤ δ)
    (loss : ∀ W ∈ F, ∀ x ∈ W, ∀ y ∈ W, dist x y ≤ length (E x) (E y) + δ) (a b : X) :
    dist a b - F.card*δ ≤ travel F E a b := by
  apply le_csInf (reachable tree E a b)
  intro s w
  obtain ⟨S,sub,h,_⟩ := Path.loss w pos loss
  have le : (S.card:ℝ) ≤ F.card := by exact_mod_cast Finset.card_le_card sub
  linarith only [h,mul_le_mul_of_nonneg_right le pos]

end UltrametricPotentials.Moments.Vary
