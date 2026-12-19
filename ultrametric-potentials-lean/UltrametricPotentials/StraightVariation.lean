import CellWalk
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Vary
open Intrinsic Perturb Filter Topology Finset
open scoped Classical
variable {X : Type*} [MetricSpace X] {n i j : ℕ}
  {D E U : X → Plane} {C : Finset X} {F : Finset (Set X)} {v : ℕ → X}
  {T : Triangulation (D ∘ v) n} {a b c : X} {s r : ℝ}

variable {Q : ℝ → X → Plane}
def slope (D U : X → Plane) (a b : X) :=
  ds (D a) (D b) (U a) (U b) / (2*dist a b)

def Major (F : Finset (Set X)) (Q : ℝ → X → Plane) (a b : X) (r : ℝ) :=
  ∃ f, Rate f (dist a b) r ∧ ∀ t, Path F (Q t) a b (f t)

theorem Major.join (eq : dist a b = dist a c + dist c b)
    (h : Major F Q a c r) (k : Major F Q c b s) : Major F Q a b (r+s) := by
  obtain ⟨f,hf,u⟩ := h
  obtain ⟨g,hg,v⟩ := k
  exact ⟨_,eq.symm ▸ hf.add hg,fun t => (u t).append (v t)⟩

theorem Major.zero (F : Finset (Set X)) (Q : ℝ → X → Plane) (a : X) : Major F Q a a 0 :=
  ⟨_,by simpa using rc 0,fun _ => .start⟩

/-- Interior velocities cancel exactly, even if the new walk has a kink. -/
theorem slope_split (x y u w z : Plane) {d t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    ds x (lin (1-t) t x y) u w / (2*(t*d)) +
      ds (lin (1-t) t x y) y w z / (2*((1-t)*d)) = ds x y u z / (2*d) := by
  have h : ds x (lin (1-t) t x y) u w = t*ds x y u w := by simp only [ds,lin]; ring
  have k : ds (lin (1-t) t x y) y w z = (1-t)*ds x y w z := by simp only [ds,lin]; ring
  rw [h,k,show 2*(t*d) = t*(2*d) by ring,show 2*((1-t)*d) = (1-t)*(2*d) by ring,
    mul_div_mul_left _ _ ht.1.ne',mul_div_mul_left _ _ (sub_pos.mpr ht.2).ne',← add_div]
  congr 1
  unfold ds
  ring

theorem straight_cut (dev : Development D C) (G : CAT X) (e : Between a c b)
    (h : Straight D a b) (U : X → Plane) :
    Straight D a c ∧ Straight D c b ∧ slope D U a b = slope D U a c + slope D U c b := by
  obtain ⟨t,ht,same⟩ := e.param G
  have le : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  subst c
  rw [Straight,Straight,slope,slope,slope,developed_segment dev G h le,G.left _ _ le,G.right _ _ le]
  refine ⟨?_,?_,(slope_split _ _ _ _ _ ht).symm⟩
  · rw [mul_pow,← show distSq (D a) (D b) = _ from h]
    simp only [distSq,lin]; ring
  · rw [mul_pow,← show distSq (D a) (D b) = _ from h]
    simp only [distSq,lin]; ring

theorem straight_major (M : Indexed D C F v T)
    (motion : ∀ x, Vel (fun t => Q t x) (D x) (U x))
    (h : Straight D a b) : Major F Q a b (slope D U a b) := by
  let G := (M.disk.mesh.tree.piece M.disk.cell).toCAT
  have dev := M.disk.mesh.charts.development G
  refine assembly M.disk.mesh.tree (fun a b => Straight D a b → Major F Q a b (slope D U a b))
    ?_ ?_ a trivial b trivial h
  · intro W hw x hx y hy line
    by_cases e : x = y
    · subst y
      simpa [slope] using Major.zero F Q x
    exact ⟨_,(motion x).distance (motion y) (dist_pos.mpr e) line,fun t => oneStep (Q t) hw hx hy⟩
  intro x z y eq left right line
  by_cases l : z = x
  · subst z; exact right line
  by_cases r : z = y
  · subst z; exact left line
  obtain ⟨p,q,k⟩ := straight_cut dev G ⟨l,r,eq⟩ line U
  rw [k]
  exact Major.join eq (left p) (right q)

end UltrametricPotentials.Moments.Vary
