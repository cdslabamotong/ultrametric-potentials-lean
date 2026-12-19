import NetBalance
import NetJunction
import NetPlane
/-! Equation (7.5), with one common choice of coordinates for every tree. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace UltrametricPotentials.Network
open Finset
open scoped Classical
variable {n m : ℕ} {b : Table n} {i j k : Fin n} {r : ℝ}

variable {p : Sites n} {φ : Coordinates n} {Y : Type*} [Fintype Y] [DecidableEq Y]

theorem complementary (b : Table n) (A : Group n) (x : Plane) (tot : ∑ i, φ x i = 1) :
    mix b id φ univ x = mix b id φ A x + mix b id φ Aᶜ x := by
  have z : gamma b (φ x) A Aᶜ = 0 := by
    apply sum_eq_zero
    intro t _
    apply sum_eq_zero
    intro C _
    simp [triple]
  have e := junction b (disjoint_compl_right (a := A)) x tot
  rw [sup_eq_union.symm, sup_compl_eq_top, z] at e
  exact sub_eq_zero.mp e

/-- At a branch the two selected groups are child groups. The third
incident group is their joint complement, either on the parent side
or on the remaining child at the root. -/
def ForkData (p : Sites n) (o : Y) (parent : Y → Y) (x : Y → Plane)
    (B : Y → Group n) (a c : Y → Y) : Prop :=
  B o = univ ∧ ∀ v,
    (kids o parent v = ∅ ∧ ∃ i, B v = {i} ∧ x v = p i) ∨
    (a v ≠ c v ∧ Disjoint (B (a v)) (B (c v)) ∧
      ((kids o parent v = {a v,c v} ∧ B v = B (a v) ∪ B (c v)) ∨
       (v = o ∧ ∃ w, a v ≠ w ∧ c v ≠ w ∧ kids o parent v = {a v,c v,w} ∧
          B w = (B (a v) ∪ B (c v))ᶜ)))

def correction (b : Table n) (φ : Coordinates n) (o : Y) (parent : Y → Y)
    (x : Y → Plane) (B : Y → Group n) (a c : Y → Y) :=
  ∑ v ∈ univ.filter (fun v => (kids o parent v).Nonempty),
    gamma b (φ (x v)) (B (a v)) (B (c v))

theorem trivalent (hn : 2 ≤ n) (hp : Function.Injective p) (hb : IsBottleneck p b)
    (hf : IsExtension p b φ) (o : Y) (parent : Y → Y) (x : Y → Plane)
    (B : Y → Group n) (a c : Y → Y) (data : ForkData p o parent x B a c) :
    0 ≤ correction b φ o parent x B a c ∧
    Real.sqrt 3 / 2 * (M p + correction b φ o parent x B a c) ≤ cost o parent euclidean x := by
  have law := planar_law hn hp hb hf
  have eq : correction b φ o parent x B a c = ∑ v, balance o parent (mix b id φ) x B v := by
    unfold correction
    rw [sum_filter]
    apply sum_congr rfl
    intro v _
    unfold balance
    rcases data.2 v with ⟨l,i,m,e⟩|⟨ne,disj,more⟩
    · have z : mix b id φ {i} (p i) = 0 :=
        (mix_vertex b id (funext (hf.at_site i)) {i}).trans (zero_inside b i)
      simp [l,m,e,z]
    have jn := junction b disj (x v) (hf.sum_one (x v))
    rcases more with ⟨l,m⟩|⟨rfl,w,h1,h2,l,m⟩
    · rw [l,m,if_pos (insert_nonempty _ _),sum_insert (by simpa using ne),sum_singleton,jn]
    · have cp := complementary b (B (a v) ∪ B (c v)) (x v) (hf.sum_one (x v))
      rw [l,data.1,if_pos (insert_nonempty _ _),sum_insert (by simp [ne,h1]),
        sum_insert (by simpa using h2),sum_singleton,m,cp]
      linarith only [jn]
  constructor
  · apply sum_nonneg
    intro v hv
    have m := (mem_filter.mp hv).2
    rcases data.2 v with ⟨l,_⟩|⟨_,disj,_⟩
    · simp [l] at m
    rw [← junction b disj (x v) (hf.sum_one (x v))]
    exact sub_nonneg.mpr (law.merge _ _ _)
  rw [eq]
  exact normalize (telescope law o parent x B data.1)

end UltrametricPotentials.Network
