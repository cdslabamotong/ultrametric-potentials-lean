import HullTraces

/-! Fix one disk and one map for each component. The construction below
also works with any other family satisfying the E4 conclusions. -/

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

abbrev Family (p : Sites n) (b : Table n) (F : Finset (Set (Fin n))) :=
  ∀ D : (retained p b F).ConnectedComponent, Disk p b D.supp.toFinset

theorem family_exists (hp : Function.Injective p) (hb : IsBottleneck p b)
    (u : Triangulates p F) (keep : Retains F p b) : Nonempty (Family p b F) := by
  have ex (D : (retained p b F).ConnectedComponent) : Nonempty (Disk p b D.supp.toFinset) := by
    obtain ⟨N,T,ι,h,φ,w⟩ := component_coordinates hp hb u keep D
    exact ⟨⟨N,T,ι,h,φ,w⟩⟩
  exact ⟨fun D => Classical.choice (ex D)⟩

def part (p : Sites n) (b : Table n) (A : Face F) :=
  (retained p b F).connectedComponentMk A

theorem belongs (p : Sites n) (b : Table n) (A : Face F) :
    A ∈ (part p b A).supp.toFinset :=
  Set.mem_toFinset.mpr (((part p b A).mem_supp_iff A).mpr rfl)

variable (a : Family p b F)

def Family.face (A : Face F) : Coordinates n := (a (part p b A)).read A

theorem Family.from_disk {D : (retained p b F).ConnectedComponent} (m : A ∈ D.supp.toFinset) :
    a.face A = (a D).read A := by
  have h : part p b A = D := (D.mem_supp_iff A).mp (Set.mem_toFinset.mp m)
  subst D
  rfl

theorem Family.site (h : i ∈ A.val) : a.face A (p i) = vertex i :=
  (a (part p b A)).site (belongs p b A) h

theorem Family.trace (hb : IsBottleneck p b) (u : Triangulates p F)
    (v : i ∈ A.val) (w : j ∈ A.val) (e : Eligible p b i j) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    a.face A (interpolate (p i) (p j) r) = lineWeights i j r :=
  (a (part p b A)).trace hb u (belongs p b A) v w e hr

theorem Family.seam (hb : IsBottleneck p b) (u : Triangulates p F)
    (e : Across p b A i j B) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    a.face A (interpolate (p i) (p j) r) = a.face B (interpolate (p i) (p j) r) := by
  have m := belongs p b A
  have v := ((part p b A).mem_supp_congr_adj e.adj).mp (Set.mem_toFinset.mp m)
  rw [a.from_disk m,a.from_disk (Set.mem_toFinset.mpr v)]
  exact (a (part p b A)).seam hb u m e hr

theorem Family.probability (h : x ∈ cell p A.val) :
    (∀ k, 0 ≤ a.face A x k) ∧ ∑ k, a.face A x k = 1 :=
  (a (part p b A)).probability (belongs p b A) h

theorem Family.bound (v : x ∈ cell p A.val) (w : y ∈ cell p A.val) :
    cutNorm b (a.face A x - a.face A y) ≤ (2 / Real.sqrt 3) * euclidean x y :=
  (a (part p b A)).bound (belongs p b A) v w

end UltrametricPotentials.Hull
