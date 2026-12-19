import NormConsequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Integrate on the finite grid of positive distances, using the class
just below each right endpoint. Heights equal to a breakpoint have zero duration. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace UltrametricPotentials.Network
open Finset
open scoped Classical
variable {n m : ℕ} {b : Table n} {i j k : Fin n} {r : ℝ}

abbrev Group (n : ℕ) := Finset (Fin n)
def grid (b : Table n) : Finset ℝ :=
  ((univ ×ˢ univ : Finset (Fin n × Fin n)).image (fun e => b e.1 e.2)).filter (0 < ·)

theorem grid_pos (h : r ∈ grid b) : 0 < r := (mem_filter.mp h).2

theorem on_grid (h : 0 < b i j) : b i j ∈ grid b :=
  mem_filter.mpr ⟨mem_image.mpr ⟨(i,j),by simp,rfl⟩,h⟩

def prev (b : Table n) (r : ℝ) : ℝ :=
  (insert 0 ((grid b).filter (· < r))).max' (insert_nonempty _ _)

def width (b : Table n) (r : ℝ) := r - prev b r

theorem prev_mem (b : Table n) (r : ℝ) :
    prev b r = 0 ∨ prev b r ∈ grid b ∧ prev b r < r := by
  unfold prev
  simpa only [mem_insert,mem_filter] using
    max'_mem (insert 0 ((grid b).filter (· < r))) (insert_nonempty _ _)

theorem prev_ge (h : r ∈ grid b) {d : ℝ} (e : r < d) : r ≤ prev b d :=
  le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨h,e⟩))

theorem prev_lt (h : r ∈ grid b) : prev b r < r := by
  rcases prev_mem b r with a|a
  · exact a.trans_lt (grid_pos h)
  · exact a.2

theorem width_pos (h : r ∈ grid b) : 0 < width b r := sub_pos.mpr (prev_lt h)

def areaSum (b : Table n) (f : ℝ → ℝ) := ∑ t ∈ grid b, width b t * f t

theorem prefix_sum (b : Table n) (d : ℝ) (hd : d = 0 ∨ d ∈ grid b) :
    ∑ t ∈ (grid b).filter (· ≤ d), width b t = d := by
  suffices ∀ S : Finset ℝ, ∀ x : ℝ, (x = 0 ∨ x ∈ grid b) →
      S = (grid b).filter (· ≤ x) → ∑ t ∈ S, width b t = x from
    this _ d hd rfl
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rintro x (rfl|hx) rfl
    · have z : (grid b).filter (· ≤ 0) = ∅ := by
        ext t
        simp only [mem_filter,Finset.not_mem_empty,iff_false]
        exact fun m => not_le.mpr (grid_pos m.1) m.2
      rw [z,sum_empty]
    · let R := (grid b).filter (· ≤ prev b x)
      have out : x ∉ R := fun h => not_le.mpr (prev_lt hx) (mem_filter.mp h).2
      have eq : (grid b).filter (· ≤ x) = insert x R := by
        ext t
        simp only [mem_filter,mem_insert,R]
        constructor
        · rintro ⟨a,h⟩
          exact h.eq_or_lt.imp id (fun q => ⟨a,prev_ge a q⟩)
        · rintro (rfl|⟨a,h⟩)
          · exact ⟨hx,le_rfl⟩
          · exact ⟨a,h.trans (prev_lt hx).le⟩
      have e := ih R (by rw [eq]; exact ssubset_insert out) (prev b x)
        ((prev_mem b x).imp_right And.left) rfl
      rw [eq,sum_insert out,e]
      exact sub_add_cancel _ _

theorem layer (u : PositiveUltra b) (i j : Fin n) :
    areaSum b (fun t => if t ≤ b i j then 1 else 0) = b i j := by
  have h := (u.nonneg i j).eq_or_lt
  unfold areaSum
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  exact prefix_sum b _ (h.imp Eq.symm on_grid)

def ball (b : Table n) (r : ℝ) (i : Fin n) : Group n := univ.filter fun j => b i j < r
def classes (b : Table n) (r : ℝ) (A : Group n) := A.image (ball b r)

@[simp] theorem in_ball : j ∈ ball b r i ↔ b i j < r := by simp [ball]
theorem own (u : PositiveUltra b) (hr : r ∈ grid b) (i : Fin n) : i ∈ ball b r i :=
  in_ball.mpr ((u.diag i).trans_lt (grid_pos hr))

theorem same_ball (u : PositiveUltra b) (h : b i j < r) : ball b r i = ball b r j := by
  ext k
  simp only [in_ball]
  have q := (u.symm j i).trans_lt h
  exact ⟨fun a => (u.tri j i k).trans_lt (max_lt q a),
    fun a => (u.tri i j k).trans_lt (max_lt h a)⟩

theorem own_iff (u : PositiveUltra b) (hr : r ∈ grid b) {C : Group n}
    (h : C ∈ classes b r univ) (i : Fin n) : i ∈ C ↔ C = ball b r i := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  exact ⟨fun a => same_ball u (in_ball.mp a),fun e => e.symm ▸ own u hr i⟩

theorem cell_interval (u : PositiveUltra b) {t : ℝ} (ht : prev b r ≤ t) (lt : t < r)
    (i j : Fin n) : j ∈ ball b r i ↔ b i j ≤ t := by
  rw [in_ball]
  refine ⟨fun e => ?_,fun e => e.trans_lt lt⟩
  rcases (u.nonneg i j).eq_or_lt with a|a
  · rw [← a]
    exact (show 0 ≤ prev b r from le_max' _ _ (mem_insert_self _ _)).trans ht
  exact (prev_ge (on_grid a) e).trans ht

def heightSum (b : Table n) (A : Group n) :=
  areaSum b fun t => ((classes b t A).card : ℝ) - 1

end UltrametricPotentials.Network
