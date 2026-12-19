import HullSegments
import HullAgreement

/-! A single field of probability coordinates on the hull. The function
has type Coordinates n to match Theorem 1.1. All analytic requirements
here are restricted to points of the convex hull. -/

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

def region (p : Sites n) : Set Plane := convexHull ℝ (Set.range p)

theorem site_mem (p : Sites n) (i : Fin n) : p i ∈ region p :=
  subset_convexHull ℝ _ (Set.mem_range_self i)

theorem between (hx : x ∈ region p) (hy : y ∈ region p) :
    segment ℝ x y ⊆ region p :=
  (convex_convexHull ℝ (Set.range p)).segment_subset hx hy

theorem edge_mem (p : Sites n) (i j : Fin n) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    interpolate (p i) (p j) r ∈ region p :=
  between (site_mem p i) (site_mem p j) (EligibleGraph.mem_segment_iff.mpr ⟨r,hr,rfl⟩)

structure OnHull (p : Sites n) (b : Table n) (φ : Coordinates n) : Prop where
  nonneg : ∀ x ∈ region p, ∀ k, 0 ≤ φ x k
  total : ∀ x ∈ region p, ∑ k, φ x k = 1
  site : ∀ i, φ (p i) = vertex i
  trace : ∀ i j, Eligible p b i j → ∀ t ∈ Set.Icc (0:ℝ) 1,
    φ (interpolate (p i) (p j) t) = lineWeights i j t
  bound : ∀ x ∈ region p, ∀ y ∈ region p,
    cutNorm b (φ x - φ y) ≤ (2 / Real.sqrt 3) * euclidean x y

variable {φ : Coordinates n} {a : Family p b F}

theorem cover (u : Triangulates p F) (m : x ∈ region p) : ∃ A : Face F, x ∈ cell p A.val := by
  obtain ⟨S,h,d⟩ := (u.hull x).mp m
  exact ⟨⟨S,h⟩,d⟩

theorem size_of_face (u : Triangulates p F) (A : Face F) : 2 ≤ n := by
  obtain ⟨i,j,k,_,pos,_⟩ := u.triangle _ A.property
  have ne : i ≠ j := by intro e; rw [e,Moments.repeatPair] at pos; exact lt_irrefl _ pos
  have q : 1 < (univ : Finset (Fin n)).card :=
    one_lt_card.mpr ⟨_,mem_univ _,_,mem_univ _,ne⟩
  rwa [card_fin] at q

theorem Glues.probability (g : Glues a φ) (u : Triangulates p F) (m : x ∈ region p) :
    (∀ k, 0 ≤ φ x k) ∧ ∑ k, φ x k = 1 := by
  obtain ⟨A,h⟩ := cover u m
  rw [g.face A h]
  exact a.probability h

theorem Glues.site (g : Glues a φ) (u : Triangulates p F) (i : Fin n) :
    φ (p i) = vertex i := by
  obtain ⟨S,m,h⟩ := u.vertices i
  exact (g.face ⟨S,m⟩ (in_cell p h)).trans (a.site h)

theorem Glues.trace (g : Glues a φ) (hb : IsBottleneck p b)
    (u : Triangulates p F) (keep : Retains F p b)
    (e : Eligible p b i j) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    φ (interpolate (p i) (p j) r) = lineWeights i j r := by
  obtain ⟨_,S,m,sub⟩ := keep e
  have h : interpolate (p i) (p j) r ∈ cell p S := by
    apply cell_mono p sub
    rw [cell_pair]
    exact EligibleGraph.mem_segment_iff.mpr ⟨r,hr,rfl⟩
  exact (g.face ⟨S,m⟩ h).trans (a.trace hb u (sub (by simp)) (sub (by simp)) e hr)

theorem Glues.hull_bound (g : Glues a φ) (u : Triangulates p F)
    (hx : x ∈ region p) (hy : y ∈ region p) :
    cutNorm b (φ x - φ y) ≤ (2 / Real.sqrt 3) * euclidean x y := by
  obtain ⟨A,_⟩ := cover u hx
  apply segment_bound (size_of_face u A) b φ _ (fun B : Face F => cell p B.val)
    (fun B => closed_cell u B.property) (fun _ m => cover u (between hx hy m))
  intro B v w h d
  rw [g.face B h,g.face B d]
  exact a.bound h d

theorem Glues.onHull (g : Glues a φ) (hb : IsBottleneck p b)
    (u : Triangulates p F) (keep : Retains F p b) : OnHull p b φ :=
  ⟨fun _ h => (g.probability u h).1,fun _ h => (g.probability u h).2,g.site u,
    fun _ _ e _ hr => g.trace hb u keep e hr,fun _ h _ d => g.hull_bound u h d⟩

end UltrametricPotentials.Hull
