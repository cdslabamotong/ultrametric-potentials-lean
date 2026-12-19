import EnergyMajorant
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Vary
open Intrinsic Perturb Filter Topology Finset
open scoped Classical
variable {X : Type*} [MetricSpace X] {n i j : ℕ}
  {D E U : X → Plane} {C : Finset X} {F : Finset (Set X)} {v : ℕ → X}
  {T : Triangulation (D ∘ v) n} {a b c : X} {s r : ℝ}

variable {p u : Config} {q : ℝ → Config} {m d cap w : Moments.Table}

/-- Keep all originally positive oriented triples positive. This includes
the faces and is an open condition at the base configuration. -/
def Preserves (n : ℕ) (p y : Config) :=
  ∀ i ≤ n, ∀ j ≤ n, ∀ k ≤ n, 0 < area (p i) (p j) (p k) → 0 < area (y i) (y j) (y k)

theorem Jet.orientation (h : Jet q p u) (n : ℕ) :
    ∀ᶠ t in 𝓝 (0:ℝ), Preserves n p (q t) := by
  let P := fun i j k t => 0 < area (p i) (p j) (p k) → 0 < area (q t i) (q t j) (q t k)
  apply eventually_bounded n (fun i t => ∀ j ≤ n, ∀ k ≤ n, P i j k t)
  intro i _
  apply eventually_bounded n (fun j t => ∀ k ≤ n, P i j k t)
  intro j _
  apply eventually_bounded n (P i j)
  intro k _
  by_cases e : 0 < area (p i) (p j) (p k)
  · have l := stays_pos (cont_area (h i).cont (h j).cont (h k).cont) (by rw [h.start]; exact e)
    exact l.mono fun _ r _ => r
  exact Eventually.of_forall fun _ r => (e r).elim

def anchor (p : Config) (q : ℝ → Config) (t : ℝ) (i : ℕ) := q t i + (p 0 - q t 0)
def relative (u : Config) (i : ℕ) := u i - u 0

theorem anchor_fixed (p : Config) (q : ℝ → Config) (t : ℝ) : anchor p q t 0 = p 0 := by
  simp [anchor]

theorem Jet.anchor (h : Jet q p u) : Jet (Vary.anchor p q) p (relative u) := by
  intro i
  constructor
  · simpa only [Vary.anchor,relative,Prod.fst_add,Prod.fst_sub,sub_self,add_zero,zero_sub,zero_add,Prod.fst_neg,Prod.snd_neg,sub_eq_add_neg]
      using (h i).1.add ((rc (p 0).1).sub (h 0).1)
  · simpa only [Vary.anchor,relative,Prod.snd_add,Prod.snd_sub,sub_self,add_zero,zero_sub,zero_add,Prod.fst_neg,Prod.snd_neg,sub_eq_add_neg]
      using (h i).2.add ((rc (p 0).2).sub (h 0).2)

theorem tracks_anchor (h : Tracks p n m q) : Tracks p n m (anchor p q) := by
  intro i j lt le adj
  filter_upwards [h i j lt le adj] with t eq
  rw [← eq]
  simp only [anchor,distSq,Prod.fst_add,Prod.snd_add,add_sub_add_right_eq_sub]

theorem work_relative (p : Config) (n : ℕ) (τ : Moments.Table) (u : Config) :
    work p n τ (relative u) = work p n τ u := by
  apply sum_congr rfl
  intro e _
  simp only [change,ds,relative,Prod.fst_sub,Prod.snd_sub]
  ring

theorem old_side (M : Indexed D C F v T) (lt : i < j) (le : j ≤ n) (adj : IsSide n i j) :
    lengths (D ∘ v) i j = corners v i j := by
  obtain ⟨W,hw,x,y⟩ := M.edge (side_edge T lt le adj) lt
  have eq : distSq (D (v i)) (D (v j)) = dist (v i) (v j) ^ 2 := (M.disk.cell W hw).1 _ x _ y
  simp only [lengths,length,Function.comp_apply,eq,Real.sqrt_sq dist_nonneg,corners]

theorem new_side (M : Indexed D C F v T) (B : Coordinates D v n) (p : Config)
    (lt : i < j) (le : j ≤ n) (adj : IsSide n i j) : B.table F p i j = lengths p i j := by
  obtain ⟨W,hw,x,y⟩ := M.edge (side_edge T lt le adj) lt
  rw [Coordinates.table,sameCell _ hw x y,B.vertex _ (lt.le.trans le),B.vertex _ le,lengths]

/-- Local minimality for positive placements of the fixed mesh,
with the first corner fixed. -/
def Minimum (B : Coordinates D v n) (F : Finset (Set X)) (d cap w : Moments.Table) :=
  ∀ᶠ y in 𝓝 (D ∘ v), y 0 = D (v 0) → Preserves n (D ∘ v) y →
    Within n d cap (B.table F y) → objective n w (corners v) ≤ objective n w (B.table F y)

def Allowed (p : Config) (n : ℕ) (d m : Moments.Table) :=
  ∀ i j, i < j → j ≤ n → IsSide n i j → m i j = 0 ∨ (m i j ≤ 0 ∧ d i j < lengths p i j)

theorem feasible (M : Indexed D C F v T) (B : Coordinates D v n)
    (old : Within n d cap (corners v)) (slack : Slack n d (corners v))
    (h : Jet q (D ∘ v) u) (track : Tracks (D ∘ v) n m q)
    (allowed : Allowed (D ∘ v) n d m) :
    ∀ᶠ t in 𝓝 (0:ℝ), (0 < t ∨ m = fun _ _ => 0) → Within n d cap (B.table F (q t)) := by
  let P := fun i j t => i < j → IsSide n i j → (0 < t ∨ m = fun _ _ => 0) →
    d i j ≤ lengths (q t) i j ∧ lengths (q t) i j ≤ cap i j
  have sides : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i ≤ n, ∀ j ≤ n, P i j t := by
    apply eventually_bounded n (fun i t => ∀ j ≤ n, P i j t)
    intro i _
    apply eventually_bounded n (P i)
    intro j le
    by_cases good : i < j ∧ IsSide n i j
    · obtain ⟨lt,adj⟩ := good
      have low := (old i j lt le).1
      have high := (old i j lt le).2 adj
      rw [← old_side M lt le adj] at low high
      have exactSide := track i j lt le adj
      rcases allowed i j lt le adj with zero|⟨neg,gap⟩
      · filter_upwards [exactSide] with t ht _ _ _
        rw [zero,mul_zero,add_zero] at ht
        simp only [lengths,length,ht] at low high ⊢
        exact ⟨low,high⟩
      have near := (continuousAt_const (y := d i j)).eventually_lt
        (cont_sq (h i).cont (h j).cont).sqrt (by rw [h.start]; exact gap)
      filter_upwards [exactSide,near] with t ht hl _ _ dir
      refine ⟨hl.le,le_trans ?_ high⟩
      have nonpos : t*m i j ≤ 0 := by
        rcases dir with hp|eq
        · exact mul_nonpos_of_nonneg_of_nonpos hp.le neg
        · rw [eq,mul_zero]
      apply Real.sqrt_le_sqrt
      rw [ht]; exact add_le_of_nonpos_right nonpos
    exact Eventually.of_forall fun _ lt adj => (good ⟨lt,adj⟩).elim
  filter_upwards [sides,B.preserve M h slack] with t side diag dir i j lt le
  by_cases adj : IsSide n i j
  · rw [new_side M B _ lt le adj]
    have both := side i (lt.le.trans le) j le lt adj dir
    exact ⟨both.1,fun _ => both.2⟩
  exact ⟨(diag i j lt le adj).le,fun k => (adj k).elim⟩

end UltrametricPotentials.Moments.Vary
