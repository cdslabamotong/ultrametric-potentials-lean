import IntrinsicSource

/-!
# Metric pieces and convex seams

All subsets carry the restriction of the ambient intrinsic distance.
A crossing between two glued pieces realizes its length through a point
of their intersection. The intersection contains interpolants of its
own points. These are the metric gluing conditions used below.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Intrinsic
open Set

variable {X : Type*} [MetricSpace X] {U V : Set X} {a b p q z : X} {t : ℝ}

def At (a b : X) (t : ℝ) (p : X) : Prop :=
  dist a p = t*dist a b ∧ dist p b = (1-t)*dist a b

def CN (a b z : X) (t : ℝ) (p : X) : Prop :=
  dist z p^2 ≤ (1-t)*dist z a^2 + t*dist z b^2 - t*(1-t)*dist a b^2

def Piece (U : Set X) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ t ∈ Icc (0:ℝ) 1, ∃ p ∈ U, At a b t p ∧ ∀ z ∈ U, CN a b z t p

def Across (U : Set X) (a b z : X) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ p ∈ U, At a b t p → CN a b z t p

structure Seam (U V : Set X) : Prop where
  cross : ∀ a ∈ U, ∀ b ∈ V, ∃ p ∈ U ∩ V, dist a b = dist a p + dist p b
  convex : ∀ a ∈ U ∩ V, ∀ b ∈ U ∩ V, ∀ t ∈ Icc (0:ℝ) 1, ∃ p ∈ U ∩ V, At a b t p

theorem Seam.symm (h : Seam U V) : Seam V U := by
  constructor
  · intro i hi j hj
    obtain ⟨p,hp,e⟩ := h.cross j hj i hi
    exact ⟨p,⟨hp.2,hp.1⟩,by rw [dist_comm i j,e,dist_comm j p,dist_comm p i,add_comm]⟩
  · rw [inter_comm]; exact h.convex

theorem At.swap (h : At a b t p) : At b a (1-t) p := by
  rw [At,dist_comm b p,dist_comm b a,dist_comm p a,h.1,h.2,sub_sub_cancel]
  exact ⟨rfl,rfl⟩

theorem rev_unit (ht : t ∈ Icc (0:ℝ) 1) : 1-t ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

theorem CN.reverse (h : CN b a z (1-t) p) : CN a b z t p := by
  unfold CN at *
  rw [sub_sub_cancel,dist_comm b a] at h
  linarith only [h]

theorem Across.symm (h : Across U a b z) : Across U b a z := by
  intro t ht p hp e
  exact (h _ (rev_unit ht) p hp e.swap).reverse

theorem At.zero (h : At a b 0 p) : p = a :=
  (dist_eq_zero.mp (by rw [h.1,zero_mul])).symm
theorem At.one (h : At a b 1 p) : p = b :=
  dist_eq_zero.mp (by rw [h.2,sub_self,zero_mul])

theorem Piece.comparison (h : Piece U) (ha : a ∈ U) (hb : b ∈ U) (hz : z ∈ U) :
    Across U a b z := by
  intro t ht p hp e
  obtain ⟨q,_,_,comp⟩ := h a ha b hb t ht
  have d := comp p hp
  unfold CN at d
  rw [dist_comm p a,e.1,e.2] at d
  have eq : p = q := dist_eq_zero.mp (sq_eq_zero_iff.mp
    (by linarith only [d,sq_nonneg (dist p q)]))
  exact eq.symm ▸ comp z hz

/-- A developed convex Euclidean cell satisfies the quadratic comparison. -/
def Cell (v : X → Plane) (U : Set X) : Prop :=
  (∀ a ∈ U, ∀ b ∈ U, Straight v a b) ∧
  ∀ a ∈ U, ∀ b ∈ U, ∀ t ∈ Icc (0:ℝ) 1, ∃ p ∈ U, v p = lin (1-t) t (v a) (v b)

theorem Cell.piece {v : X → Plane} (h : Cell v U) : Piece U := by
  intro a ha b hb t ht
  obtain ⟨p,hp,e⟩ := h.2 a ha b hb t ht
  have id (z : X) (hz : z ∈ U) : distSq (v z) (v p) = dist z p^2 := h.1 z hz p hp
  have ab : distSq (v a) (v b) = dist a b^2 := h.1 a ha b hb
  have comp (z : X) (hz : z ∈ U) :
      dist z p^2 = (1-t)*dist z a^2 + t*dist z b^2 - t*(1-t)*dist a b^2 := by
    rw [← id z hz,e,chord_identity,ab,show distSq (v z) (v a) = _ from h.1 z hz a ha,
      show distSq (v z) (v b) = _ from h.1 z hz b hb]
  refine ⟨p,hp,⟨?_,?_⟩,fun z hz => (comp z hz).le⟩
  · apply (sq_eq_sq₀ dist_nonneg (mul_nonneg ht.1 dist_nonneg)).mp
    rw [comp a ha,dist_self]; ring
  · apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) dist_nonneg)).mp
    rw [dist_comm,comp b hb,dist_self,dist_comm b a]; ring

/-- Recover the constant-speed bicombing from comparison witnesses. -/
def Piece.toCAT (h : Piece (univ : Set X)) : CAT X := by
  classical
  have ex (a b : X) (t : ℝ) : ∃ p : X, t ∈ Icc (0:ℝ) 1 →
      At a b t p ∧ ∀ z, CN a b z t p := by
    by_cases ht : t ∈ Icc (0:ℝ) 1
    · obtain ⟨p,_,e,hp⟩ := h a (mem_univ _) b (mem_univ _) t ht
      exact ⟨p,fun _ => ⟨e,fun z => hp z (mem_univ z)⟩⟩
    · exact ⟨a,fun he => (ht he).elim⟩
  let f := fun a b t => (ex a b t).choose
  have good (a b : X) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      At a b t (f a b t) ∧ ∀ z, CN a b z t (f a b t) := (ex a b t).choose_spec ht
  refine ⟨f,fun a b => (good a b 0 ⟨le_rfl,zero_le_one⟩).1.zero,
    fun a b => (good a b 1 ⟨zero_le_one,le_rfl⟩).1.one,?_,
    fun a b z t ht => (good a b t ht).2 z⟩
  intro a b s t hs ht
  have ps := (good a b s hs).1
  have pt := (good a b t ht).1
  have cn := (good a b t ht).2 (f a b s)
  unfold CN at cn
  rw [dist_comm _ a,ps.1,ps.2] at cn
  apply le_antisymm
  · apply (sq_le_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
    rw [mul_pow,sq_abs]
    linarith only [cn]
  · rw [← abs_of_nonneg (dist_nonneg (x:=a) (y:=b)),← abs_mul,sub_mul,← ps.1,← pt.1]
    apply abs_sub_le_iff.mpr
    constructor <;> linarith only [dist_triangle a (f a b s) (f a b t),
      dist_triangle a (f a b t) (f a b s),dist_comm (f a b s) (f a b t)]

end UltrametricPotentials.Intrinsic
