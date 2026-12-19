import CompatibleCharts
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Vary
open Intrinsic Perturb Filter Topology Finset
open scoped Classical
variable {X : Type*} [MetricSpace X] {n i j : ℕ}
  {D E U : X → Plane} {C : Finset X} {F : Finset (Set X)} {v : ℕ → X}
  {T : Triangulation (D ∘ v) n} {a b c : X} {s r : ℝ}

variable {p : Config} {W : Set X} {k : ℕ}

theorem nested_mix {s t : ℝ} (ne : 1-t ≠ 0) (x y z : Plane) :
    point (point x y (s/(1-t))) z t = mix3 x y z s t := by
  apply Prod.ext <;> simp only [mix3,point,lin] <;> field_simp <;> left <;> ring

theorem Placement.realize (M : Indexed D C F v T) (h : Placement D v n F p E)
    (hw : W ∈ F) (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (sum : s+t ≤ 1) :
    ∃ x ∈ W, D x = mix3 (D a) (D b) (D c) s t ∧ E x = mix3 (E a) (E b) (E c) s t := by
  by_cases e : t = 1
  · subst t
    have z : s = 0 := by linarith
    exact ⟨c,hc,by simp [mix3,z]⟩
  have good : 0 < 1-t := sub_pos.mpr (lt_of_le_of_ne (by linarith) e)
  have z : s/(1-t) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hs good.le,(div_le_iff₀ good).mpr (by linarith)⟩
  have u : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht,by linarith⟩
  have convex := (M.disk.cell W hw).2
  obtain ⟨y,hy,l⟩ := convex a ha b hb _ z
  obtain ⟨x,hx,r⟩ := convex y hy c hc _ u
  have l' := h.2 W hw a ha b hb y hy _ z l
  have r' := h.2 W hw y hy c hc x hx _ u r
  change D x = point (D y) (D c) t at r
  change D y = point (D a) (D b) (s/(1-t)) at l
  rw [l,nested_mix good.ne'] at r
  rw [l',nested_mix good.ne'] at r'
  exact ⟨x,hx,r,r'⟩

theorem Placement.evaluate (M : Indexed D C F v T) (h : Placement D v n F p E)
    (hw : W ∈ F) (f : Triangle D v n W i j k) {x : X} (hx : x ∈ W)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (sum : s+t ≤ 1)
    (e : D x = mix3 (D (v i)) (D (v j)) (D (v k)) s t) :
    E x = mix3 (p i) (p j) (p k) s t := by
  obtain ⟨hi,hj,hk⟩ := f.bounds
  obtain ⟨y,hy,l,r⟩ := h.realize M hw ((f.marks i hi).mpr (by simp))
    ((f.marks j hj).mpr (by simp)) ((f.marks k hk).mpr (by simp)) hs ht sum
  have line := (M.disk.cell W hw).1 x hx y hy
  have same : x = y := by
    apply dist_eq_zero.mp
    simp [Straight,e,l,distSq] at line
    exact sq_eq_zero_iff.mp line.symm
  rw [same,r,h.1 _ hi,h.1 _ hj,h.1 _ hk]

theorem placement_unique (M : Indexed D C F v T) (faces : Triangular D v n F)
    (p : Config) : ∃! E, Placement D v n F p E := by
  obtain ⟨B,g⟩ := coordinates_exist M faces
  refine ⟨B.warp p,g p,?_⟩
  intro E h
  funext x
  obtain ⟨W,hw,hx⟩ := M.disk.mesh.tree.cover x (Set.mem_univ x)
  obtain ⟨_,_,_,f⟩ := faces W hw
  obtain ⟨_,_,hs,ht,st,e⟩ := f.covers x hx
  exact (h.evaluate M hw f hx hs ht st e).trans ((g p).evaluate M hw f hx hs ht st e).symm

end UltrametricPotentials.Moments.Vary
