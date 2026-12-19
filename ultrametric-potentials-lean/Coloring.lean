import NetPlane

/-!
# Draft 11. Simultaneous colorings of the original planar sites

An edge of the threshold graph on colors is witnessed by *any* two
sites of those colors. The intermediate sites of a color walk may
therefore change representatives for free. No representatives are fixed.
-/

set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Coloring
open Finset Network
open scoped Classical
variable {n m : ℕ} {p : Sites n} {c : Fin n → Fin m} {b : Table n}
  {β : Table m} {φ : Coordinates n}

def step (p : Sites n) (c : Fin n → Fin m) (r : ℝ) (a d : Fin m) :=
  ∃ i j, c i = a ∧ c j = d ∧ euclidean (p i) (p j) ≤ r

def walk (p : Sites n) (c : Fin n → Fin m) (r : ℝ) :=
  Relation.ReflTransGen (step p c r)

def Threshold (p : Sites n) (c : Fin n → Fin m) (β : Table m) : Prop :=
  (∀ a d, 0 ≤ β a d) ∧ ∀ a d r, 0 ≤ r → (β a d ≤ r ↔ walk p c r a d)

theorem mono {r s : ℝ} {a d : Fin m} (h : r ≤ s) (t : walk p c r a d) :
    walk p c s a d :=
  Relation.ReflTransGen.mono
    (fun _ _ ⟨i,j,e,f,l⟩ => ⟨i,j,e,f,l.trans h⟩) t

def prices (p : Sites n) : Finset ℝ :=
  insert 0 ((univ : Finset (Fin n × Fin n)).image
    (fun x => euclidean (p x.1) (p x.2)))

theorem mem_prices (p : Sites n) (i j : Fin n) :
    euclidean (p i) (p j) ∈ prices p :=
  mem_insert_of_mem (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)

theorem lower {a d : Fin m} {r : ℝ} (hr : 0 ≤ r) (path : walk p c r a d) :
    ∃ s ∈ prices p, 0 ≤ s ∧ s ≤ r ∧ walk p c s a d := by
  induction path with
  | refl => exact ⟨0,mem_insert_self _ _,le_rfl,hr,.refl⟩
  | @tail u v _ edge ih =>
    obtain ⟨s,hs,nn,lr,t⟩ := ih
    obtain ⟨i,j,hi,hj,l⟩ := edge
    let z := euclidean (p i) (p j)
    refine ⟨max s z,?_,nn.trans (le_max_left _ _),max_le lr l,?_⟩
    · rcases max_choice s z with e|e
      · rw [e]; exact hs
      · rw [e]; exact mem_prices p i j
    · exact Relation.ReflTransGen.tail (mono (le_max_left s z) t)
        ⟨i,j,hi,hj,le_max_right _ _⟩

theorem exists_table (p : Sites n) (onto : Function.Surjective c) :
    ∃ β, Threshold p c β := by
  have least (a d : Fin m) :
      ∃ s, 0 ≤ s ∧ ∀ r, 0 ≤ r → (s ≤ r ↔ walk p c r a d) := by
    let f := (prices p).filter (fun s => 0 ≤ s ∧ walk p c s a d)
    obtain ⟨i,hi⟩ := onto a
    obtain ⟨j,hj⟩ := onto d
    have ne : f.Nonempty := ⟨_,mem_filter.mpr
      ⟨mem_prices p i j,e_nonneg _ _,Relation.ReflTransGen.single ⟨i,j,hi,hj,le_rfl⟩⟩⟩
    obtain ⟨_,nn,path⟩ := mem_filter.mp (f.min'_mem ne)
    refine ⟨f.min' ne,nn,fun r hr => ⟨fun h => mono h path,fun w => ?_⟩⟩
    obtain ⟨t,ht,ht0,hle,wt⟩ := lower hr w
    exact (f.min'_le t (mem_filter.mpr ⟨ht,ht0,wt⟩)).trans hle
  choose β nb h using least
  exact ⟨β,nb,h⟩

theorem ultra (hp : Function.Injective p) (t : Threshold p c β) : PositiveUltra β := by
  have path (a d : Fin m) : walk p c (β a d) a d := (t.2 a d _ (t.1 a d)).mp le_rfl
  have sym (a d : Fin m) : β a d ≤ β d a := by
    apply (t.2 _ _ _ (t.1 d a)).mpr
    have rev : Symmetric (step p c (β d a)) := by
      rintro _ _ ⟨i,j,hi,hj,l⟩
      exact ⟨j,i,hj,hi,(e_symm _ _).le.trans l⟩
    exact Relation.ReflTransGen.symmetric rev (path d a)
  constructor
  · intro i
    exact le_antisymm ((t.2 i i 0 le_rfl).mpr .refl) (t.1 i i)
  · intro a d h
    refine lt_of_le_of_ne (t.1 a d) (fun e => h ?_)
    have h0 := (t.2 a d 0 le_rfl).mp e.ge
    obtain ⟨b,hb⟩ := exists_bottleneck p
    apply Relation.reflTransGen_minimal (r' := Eq) (fun _ => rfl)
      (fun {_ _ _} r s => r.trans s) _ h0
    rintro _ _ ⟨i,j,hi,hj,l⟩
    have ij : i = j := by
      by_contra bad
      exact (not_lt_of_ge ((direct_le hb i j).trans l)) (hb.positive hp bad)
    exact hi.symm.trans ((congrArg c ij).trans hj)
  · exact fun a d => le_antisymm (sym a d) (sym d a)
  · intro a d e
    exact (t.2 a e _ ((t.1 a d).trans (le_max_left _ _))).mpr
      (Relation.ReflTransGen.trans (mono (le_max_left _ _) (path a d))
        (mono (le_max_right _ _) (path d e)))

theorem site_bound (t : Threshold p c β) (i j : Fin n) :
    β (c i) (c j) ≤ siteDist p i j :=
  (t.2 _ _ _ (e_nonneg _ _)).mpr
    (Relation.ReflTransGen.single ⟨i,j,rfl,rfl,le_rfl⟩)

def push (c : Fin n → Fin m) (φ : Coordinates n) : Coordinates m :=
  fun x a => ∑ i, φ x i * vertex (c i) a

theorem evaluate (y : Fin m → ℝ) (c : Fin n → Fin m) (φ : Coordinates n) (x : Plane) :
    (∑ a, y a * push c φ x a) = ∑ i, y (c i) * φ x i := by
  simp only [push, mul_sum]
  rw [sum_comm]
  simp [vertex]

theorem basis (i : Fin n) (f : Fin n → ℝ) :
    ∑ k, vertex i k * f k = f i := by simp [vertex]

theorem push_site (h : IsExtension p b φ) (c : Fin n → Fin m) (i : Fin n) (a : Fin m) :
    push c φ (p i) a = vertex (c i) a := by
  simp only [push,h.at_site]
  exact basis i (fun k => vertex (c k) a)

structure Conclusion (p : Sites n) (c : Fin n → Fin m) (β : Table m)
    (ψ : Coordinates m) : Prop where
  continuous : Continuous ψ
  positive : ∀ x a, 0 ≤ ψ x a
  mass : ∀ x, ∑ a, ψ x a = 1
  at_site : ∀ i a, ψ (p i) a = vertex (c i) a
  trace : ∀ i j, i ≠ j → β (c i) (c j) = euclidean (p i) (p j) →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ a, ψ (interpolate (p i) (p j) t) a =
      (1-t)*vertex (c i) a + t*vertex (c j) a
  bound : ∀ D : Cut m, ∀ x y, |potential β ψ D x - potential β ψ D y| ≤ K * euclidean x y

theorem pushforward (hn : 2 ≤ n) (hp : Function.Injective p)
    (hb : IsBottleneck p b) (h : IsExtension p b φ) (u : PositiveUltra β)
    (dom : ∀ i j, β (c i) (c j) ≤ siteDist p i j) :
    Conclusion p c β (push c φ) := by
  have sub := restriction u c dom hb
  constructor
  · apply continuous_pi
    intro a
    exact continuous_finset_sum _ (fun i _ =>
      ((continuous_apply i).comp h.continuous_map).mul continuous_const)
  · intro x a
    apply sum_nonneg
    intro i _
    exact mul_nonneg (h.nonneg x i) (by unfold vertex; split <;> norm_num)
  · intro x
    simpa [h.sum_one] using evaluate (fun _ => 1) c φ x
  · exact push_site h c
  · intro i j hij eq t t0 t1 a
    have el : Eligible p b i j := (eligible_iff_length hb).mpr
      ⟨hij,le_antisymm (eq.symm.le.trans (sub i j)) (direct_le hb i j)⟩
    simp only [push,h.on_segment i j el t t0 t1,add_mul,sum_add_distrib,mul_assoc,← mul_sum]
    rw [basis i (fun k => vertex (c k) a),basis j (fun k => vertex (c k) a)]
  · intro D x y
    have co : Compatible b (signed β D ∘ c) :=
      fun i j ne => (signed_compatible u D (c i) (c j) ne).trans (sub i j)
    have le := (compatible_bound hn (hb.toUltra hp) co (difference_zero_sum h.sum_one x y)).trans
      (((simultaneous_iff_norm hn b φ K).mp h.ordinary_cut) x y)
    unfold potential
    rw [evaluate,evaluate]
    simpa only [pairing,Function.comp_apply,Pi.sub_apply,mul_sub,sum_sub_distrib] using le

/-- The field is fixed outside the quantifiers over colorings and their bottleneck tables. -/
theorem simultaneous (hn : 2 ≤ n) (p : Sites n) (hp : Function.Injective p) :
    ∃ b, IsBottleneck p b ∧ ∃ φ, IsExtension p b φ ∧
      ∀ (m : ℕ) (c : Fin n → Fin m), Function.Surjective c →
        (∃ β, Threshold p c β) ∧ ∀ β, Threshold p c β →
          PositiveUltra β ∧ Conclusion p c β (push c φ) := by
  obtain ⟨b,hb,φ,h⟩ := theorem11 n hn p hp
  refine ⟨b,hb,φ,h,fun _ _ onto => ⟨exists_table p onto,fun _ ht => ?_⟩⟩
  have u := ultra hp ht
  exact ⟨u,pushforward hn hp hb h u (site_bound ht)⟩

#print axioms simultaneous
#print axioms pushforward

end UltrametricPotentials.Coloring
