import NetGeometry
import NetMark
import NetTrivalent
import NetThreshold
import NetDisk

/-!
# Draft 9, Section 7

The contact law is uniform in the groups, evaluation points and network.
The final theorems below use only the original site data. The geometric
form takes the infimum over connected unions of Euclidean segments.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace UltrametricPotentials.Network
open Finset
open scoped Classical
variable {n m : ℕ} {b : Table n} {i j k : Fin n} {r : ℝ}


theorem partition_time (u : PositiveUltra b) {t : ℝ} (ht : 0 ≤ t) :
    (∃ r ∈ grid b, prev b r ≤ t ∧ t < r ∧
      ∀ i, closedCell b t i = ball b r i) ∨ ∀ i, closedCell b t i = univ := by
  let R := (grid b).filter (t < ·)
  by_cases a : R.Nonempty
  · let s := R.min' a
    have e := mem_filter.mp (show s ∈ R from min'_mem _ _)
    have le : prev b s ≤ t := by
      rcases prev_mem b s with q|⟨m,l⟩
      · exact q.le.trans ht
      exact le_of_not_gt fun v => not_le.mpr l (min'_le R _ (mem_filter.mpr ⟨m,v⟩))
    left
    refine ⟨s,e.1,le,e.2,fun i => ?_⟩
    ext j
    simp only [closedCell,mem_filter,mem_univ,true_and]
    exact (cell_interval u le e.2 i j).symm
  right
  intro i
  apply eq_univ_of_forall
  intro j
  refine mem_filter.mpr ⟨mem_univ _,le_of_not_gt fun l => ?_⟩
  exact a ⟨b i j,mem_filter.mpr ⟨on_grid (ht.trans_lt l),l⟩⟩

theorem Law.absolute {X : Type*} {d : X → X → ℝ} {H : ℝ} {P : Group n → X → ℝ}
    (law : Law d H P) (sym : ∀ x y, d x y = d y x) (A : Group n) (x y : X) :
    |P A x - P A y| ≤ K * d x y := by
  apply abs_le.mpr
  constructor
  · linarith only [law.step A x y]
  simpa only [sym y x] using law.step A y x

/-- Select the coordinates before choosing a group, network or contact.
The embedding maps placed site indices to the full label set. -/
theorem placed (u : PositiveUltra b) {q : Sites m} (hm : 2 ≤ m)
    (hp : Function.Injective q) (ι : Fin m → Fin n)
    (dom : ∀ i j, b (ι i) (ι j) ≤ siteDist q i j) :
    ∃ c : Table m, IsBottleneck q c ∧ ∃ f : Coordinates m, IsExtension q c f ∧
      Law euclidean (heightSum b univ) (mix b ι f) ∧
      ∀ i j, i ≠ j → b (ι i) (ι j) = siteDist q i j →
        ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ A : Group n,
        mix b ι f A (interpolate (q i) (q j) t) =
          (1-t)*charge b A (ι i) + t*charge b A (ι j) := by
  obtain ⟨c,hc,f,hf⟩ := theorem11 m hm q hp
  obtain ⟨law,edge⟩ := restricted_law u ι dom hm hp hc hf
  exact ⟨c,hc,f,hf,law,fun i j ne eq t ht =>
    mix_trace b ι (hf.on_segment _ _ (edge i j ne eq) t ht.1 ht.2)⟩

theorem wire_contact {Y : Type*} {P : Group n → Plane → ℝ} {H : ℝ}
    (law : Law euclidean H P) (I : Finset Y) (ne : I.Nonempty)
    (a : Y → Plane) (B : Y → Group n) (all : I.biUnion B = univ)
    (E : Edges) (conn : IsPreconnected (wire E)) (onWire : ∀ j ∈ I, a j ∈ wire E) :
    H + ∑ j ∈ I, P (B j) (a j) ≤ K * length euclidean E := by
  have sub : (↑(I.image a) : Set Plane) ⊆ wire E := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact onWire i hi
  obtain ⟨F,sp,c⟩ := distribute E _ conn sub
  exact (contact law e_symm e_nonneg I ne a B all F sp).trans (mul_le_mul_of_nonneg_left c Kpos.le)

/-- The two entries are, respectively, the asserted universal lower
bound and equality for the explicit three-terminal configuration. -/
theorem sharp_gilbert_pollak :
    (∀ (n : ℕ), 2 ≤ n → ∀ p : Sites n, Function.Injective p →
      Real.sqrt 3 / 2 * M p ≤ S p) ∧ M triangle = 2 ∧ S triangle = Real.sqrt 3 :=
  ⟨fun _ hn p hp => gilbert_pollak hn p hp,sharp⟩

/-- An expanded statement independent of the cut presentation.
M is the minimum over connected graphs on exactly the given labels.
S is the infimum over finite connected unions covering all sites. -/
theorem section7 (hn : 2 ≤ n) (p : Sites n) (hp : Function.Injective p) :
    IsLeast {l | ∃ F : Finset (Fin n × Fin n), (∀ i j, linked F i j) ∧
      l = ∑ e ∈ F, euclidean (p e.1) (p e.2)} (M p) ∧
    Real.sqrt 3 / 2 * M p ≤
      sInf {l | ∃ E : Edges, IsPreconnected (wire E) ∧ (∀ i, p i ∈ wire E) ∧
        l = ∑ e ∈ E, euclidean e.1 e.2} := by
  constructor
  · simpa only [paths_iff,mem_univ,forall_true_left,length,siteDist] using
      spanning_minimum hp (show 0 < n by omega)
  have h := geometric_gp hn p hp
  have eq (E : Edges) : (↑(univ.image p) : Set Plane) ⊆ wire E ↔ ∀ i, p i ∈ wire E := by
    constructor
    · exact fun s i => s (mem_image_of_mem _ (mem_univ i))
    rintro s x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact s _
  simpa only [wireLength,eq,length] using h


/-- Equation (7.6) with the mark quantified over the whole closed segment
and the infimum taken over finite connected unions of segments. -/
theorem marked_segment {p : Sites n} (hn : 2 ≤ n) (hp : Function.Injective p)
    (hb : IsBottleneck p b) (e : Eligible p b i j) {z : Plane}
    (hz : z ∈ segment ℝ (p i) (p j)) :
    let d := siteDist p i j
    let δ := delta p j
    Real.sqrt 3 / 2 * (M p - min δ (euclidean z (p j) * (d + δ) / (2*d))) ≤
      wireLength (marked p j z) := by
  obtain ⟨t,ht,rfl⟩ := EligibleGraph.mem_segment_iff.mp hz
  intro d δ
  rw [geometric_eq (marked p j _) (insert_nonempty _ _)]
  exact marked_edge hn hp hb e ht.1 ht.2

theorem correction_flat {Y : Type*} [Fintype Y] [DecidableEq Y]
    (u : PositiveUltra b) (eq : ∀ i j k l, i ≠ j → k ≠ l → b i j = b k l)
    {p : Sites n} (φ : Coordinates n) {o : Y} {parent : Y → Y} {x : Y → Plane}
    {B : Y → Group n} {a c : Y → Y} (data : ForkData p o parent x B a c) :
    correction b φ o parent x B a c = 0 := by
  apply sum_eq_zero
  intro v hv
  rcases data.2 v with ⟨no,_⟩|⟨_,d,_⟩
  · have ne := (mem_filter.mp hv).2
    simp [no] at ne
  exact junction_flat u _ d eq

theorem mst_positive (hn : 2 ≤ n) (p : Sites n) (hp : Function.Injective p) :
    0 < M p := by
  obtain ⟨b,hb⟩ := exists_bottleneck p
  have u := hb.toUltra hp
  have costs {T : Group n} {l : ℝ} (t : Tree (siteDist p) T l) :
      0 ≤ l ∧ (2 ≤ T.card → 0 < l) := by
    induction t with
    | one => simp
    | @grow A l x y t hx hy ih =>
      have ne : x ≠ y := fun h => hy (h ▸ hx)
      have pos := add_pos_of_nonneg_of_pos ih.1 ((u.pos ne).trans_le (direct_le hb x y))
      exact ⟨pos.le,fun _ => pos⟩
  rw [M,plane_mst hp hb (by omega)]
  exact (costs (prim u (plane_greedy hb) ⟨⟨0,by omega⟩,mem_univ _⟩)).2 (by simpa using hn)

/-- The sharp constant as a minimum of the set of ratios. -/
theorem steiner_ratio :
    IsLeast {q : ℝ | ∃ (n : ℕ) (_ : 2 ≤ n) (p : Sites n),
      Function.Injective p ∧ q = S p / M p} (Real.sqrt 3 / 2) := by
  constructor
  · exact ⟨3,by decide,triangle,triangle_inj,by rw [sharp.1,sharp.2]⟩
  rintro _ ⟨_,hn,p,hp,rfl⟩
  exact (le_div_iff₀ (mst_positive hn p hp)).mpr (gilbert_pollak hn p hp)

/-- An independent reader can inspect this formulation without unfolding
any project definitions. Distances use the Euclidean square root formula. -/
theorem explicit_bound (hn : 2 ≤ n) (p : Fin n → ℝ × ℝ) (hp : Function.Injective p) :
    let d := fun x y : ℝ × ℝ => Real.sqrt ((x.1-y.1)^2 + (x.2-y.2)^2)
    ∃ L : ℝ, 0 < L ∧
      IsLeast {l | ∃ F : Finset (Fin n × Fin n),
        (∀ i j, Relation.ReflTransGen (fun x y => (x,y) ∈ F ∨ (y,x) ∈ F) i j) ∧
        l = ∑ e ∈ F, d (p e.1) (p e.2)} L ∧
      Real.sqrt 3 / 2 * L ≤ sInf {l | ∃ E : Finset ((ℝ × ℝ) × (ℝ × ℝ)),
        let W := ⋃ e ∈ (↑E : Set ((ℝ × ℝ) × (ℝ × ℝ))), segment ℝ e.1 e.2
        IsPreconnected W ∧ (∀ i, p i ∈ W) ∧ l = ∑ e ∈ E, d e.1 e.2} := by
  intro d
  have eq : d = euclidean := by
    funext x y
    exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (euclidean_spec x y).1).mp
      ((Real.sq_sqrt (distSq_nonneg x y)).trans (euclidean_spec x y).2.symm)
  rw [eq]
  exact ⟨M p,mst_positive hn p hp,section7 hn p hp⟩

end UltrametricPotentials.Network
