import CutExit

/-!
# Equilibrium and the exact cut identity (5.4)

The stress table is symmetric. The two real row sums are the two
components of equilibrium (5.3). There is no sign restriction on any
boundary side. All sums use actual corner occurrences.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments
open Finset

abbrev Table := ℕ → ℕ → ℝ

def vertices (n : ℕ) := range (n+1)
def arc (m : ℕ) := (vertices m).erase 0

variable {n m i j : ℕ} {p : ℕ → Plane} {σ : Table} {T : Triangulation p n}

theorem mem_vertices : i ∈ vertices n ↔ i ≤ n := by
  rw [vertices,mem_range]; omega

theorem mem_arc : i ∈ arc m ↔ 0 < i ∧ i ≤ m := by
  rw [arc,mem_erase,mem_vertices]; omega

structure Equilibrium (p : ℕ → Plane) (n : ℕ) (σ : Table) : Prop where
  symm : ∀ i ≤ n, ∀ j ≤ n, σ i j = σ j i
  x : ∀ i ≤ n, ∑ j ∈ vertices n, σ i j * ((p j).1 - (p i).1) = 0
  y : ∀ i ≤ n, ∑ j ∈ vertices n, σ i j * ((p j).2 - (p i).2) = 0

def moment (p : ℕ → Plane) (σ : Table) (q : Plane) (i j : ℕ) :=
  σ i j * area (p i) (p j) q

theorem Equilibrium.row (e : Equilibrium p n σ) (q : Plane) (hi : i ≤ n) :
    ∑ j ∈ vertices n, moment p σ q i j = 0 := by
  calc
    _ = ((p i).1-q.1) * (∑ j ∈ vertices n, σ i j * ((p j).2 - (p i).2)) -
        ((p i).2-q.2) * (∑ j ∈ vertices n, σ i j * ((p j).1 - (p i).1)) := by
      rw [mul_sum,mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      unfold moment area Tight.orient
      ring
    _ = 0 := by rw [e.x _ hi,e.y _ hi]; ring

theorem Equilibrium.internal (e : Equilibrium p n σ) (q : Plane)
    {S : Finset ℕ} (sub : S ⊆ vertices n) :
    ∑ i ∈ S, ∑ j ∈ S, moment p σ q i j = 0 := by
  have opposite : ∑ i ∈ S, ∑ j ∈ S, moment p σ q i j =
      -(∑ i ∈ S, ∑ j ∈ S, moment p σ q i j) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    unfold moment
    rw [e.symm i (mem_vertices.mp (sub hi)) j (mem_vertices.mp (sub hj)),
      flip (p j) (p i),mul_neg]
  linarith only [opposite]

/-- The sum across any cut is zero for any choice of center. -/
theorem Equilibrium.cut (e : Equilibrium p n σ) (q : Plane) {S : Finset ℕ}
    (sub : S ⊆ vertices n) :
    ∑ i ∈ S, ∑ j ∈ vertices n \ S, moment p σ q i j = 0 := by
  simp_rw [sum_sdiff_eq_sub sub]
  rw [sum_sub_distrib,e.internal q sub]
  exact sub_eq_zero.mpr (sum_eq_zero (fun i hi => e.row q (mem_vertices.mp (sub hi))))

/-- Only internal diagonals are constrained. Relative to the root
corner it suffices that all its internal spokes have positive stress. -/
structure Supported (T : Triangulation p n) (σ : Table) : Prop where
  diagonal : ∀ i j, i+1 < j → j ≤ n → (0 < i ∨ j < n) →
    0 ≤ σ i j ∧ (0 < σ i j → Chord T i j)
  spoke : ∀ k, 1 < k → k < n → T.edge 0 k → 0 < σ 0 k

theorem BoundaryCut.term {s : ℝ} (cut : BoundaryCut T m s)
    (e : Equilibrium p n σ) (h : Supported T σ)
    (hi : i ∈ arc m) (hj : j ∈ vertices n \ arc m) :
    moment p σ (axis p s) i j ≤ 0 := by
  obtain ⟨ip,im⟩ := mem_arc.mp hi
  obtain ⟨jn,out⟩ := mem_sdiff.mp hj
  rw [mem_vertices] at jn
  rw [mem_arc] at out
  have mn := cut.bound
  change σ i j * torque p i j s ≤ 0
  by_cases first : j = 0
  · subst j
    rw [e.symm i (by omega) 0 (by omega),at_vertex]
    by_cases u : i = 1
    · rw [u,height_one]; simp
    obtain ⟨pos,inc⟩ := h.diagonal 0 i (by omega) (by omega) (by omega)
    rcases pos.eq_or_lt with zero|strict
    · rw [← zero,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos pos
      (neg_nonpos.mpr (mul_nonneg cut.forward.le (cut.above i ip im (inc strict))))
  have mj : m < j := by omega
  by_cases last : j = i+1
  · have eq : i = m := by omega
    subst i; rw [last,cut.side,mul_zero]
  obtain ⟨pos,inc⟩ := h.diagonal i j (by omega) jn (Or.inl ip)
  rcases pos.eq_or_lt with zero|strict
  · rw [← zero,zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos pos (cut.sign ip im mj (inc strict))

/-- The strict force is the preceding internal spoke, even if the
cut runs along a different spoke or reaches a boundary vertex. -/
theorem BoundaryCut.contradiction {s : ℝ} (cut : BoundaryCut T m s)
    (e : Equilibrium p n σ) (h : Supported T σ) {k : ℕ}
    (hk : 1 < k) (kn : k < n) (edge : T.edge 0 k) (pos : 0 < height p k)
    (km : k ≤ m) : False := by
  have sub : arc m ⊆ vertices n := fun _ hi =>
    mem_vertices.mpr ((mem_arc.mp hi).2.trans cut.bound.le)
  have hk' : k ∈ arc m := mem_arc.mpr ⟨by omega,km⟩
  have h0 : 0 ∈ vertices n \ arc m := mem_sdiff.mpr
    ⟨mem_vertices.mpr (Nat.zero_le _),by rw [mem_arc]; omega⟩
  have strict : moment p σ (axis p s) k 0 < 0 := by
    change σ k 0 * torque p k 0 s < 0
    rw [e.symm k kn.le 0 (Nat.zero_le _),at_vertex]
    exact mul_neg_of_pos_of_neg (h.spoke k hk kn edge) (neg_neg_of_pos (mul_pos cut.forward pos))
  have neg : ∑ i ∈ arc m, ∑ j ∈ vertices n \ arc m, moment p σ (axis p s) i j < 0 := by
    apply sum_neg' (fun _ hi => sum_nonpos (fun _ hj => cut.term e h hi hj))
    exact ⟨k,hk',sum_neg' (fun _ hj => cut.term e h hk' hj) ⟨0,h0,strict⟩⟩
  exact neg.ne (e.cut _ sub)

/-- Every spoke after the first boundary side lies strictly to its left.
The predecessor is included. This is the strict half-turn test for a
positively oriented fan, including fans that could wrap more than once. -/
theorem moments_across_a_cut (e : Equilibrium p n σ) (h : Supported T σ)
    (i : ℕ) (a : 1 < i) (b : i ≤ n) (edge : T.edge 0 i) : 0 < height p i := by
  by_contra! no
  obtain ⟨_,_,_,hk,kn,f,z,le,cut⟩ := bad_spoke (T:=T) ⟨i,a,b,edge,no⟩
  exact cut.contradiction e h hk kn f z le

end UltrametricPotentials.Moments
