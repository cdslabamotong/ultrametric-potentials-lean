import SharedFaces

/-!
# Equality of the two walk metrics under all facewise affine placements
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Present
open Finset Collapse Vary Perturb Topology Filter
open scoped Classical
variable {n l i j k r : ℕ} {K L : Faces} {p q : Config} {b cap w : Moments.Table}

open Intrinsic
variable {X : Type*} [MetricSpace X] {D E : X → Plane} {C : Finset X}
  {F : Finset (Set X)} {v : ℕ → X} {R : Triangulation (D ∘ v) n}
  {W U : Set X} {x y : X} {T : Pattern n} {g : X → Node} {z : Presentation n}

omit [MetricSpace X] in
theorem image_walk {s : ℝ} {H : Node → Plane} (inj : Function.Injective g)
    (eq : ∀ a, E a = H (g a)) :
    Vary.Path F E x y s ↔ Vary.Path (F.image (fun W => g '' W)) H (g x) (g y) s := by
  constructor
  · intro h
    induction h with
    | start => exact .start
    | @step a d _ A _ hw ha hd ih =>
      rw [eq a,eq d]
      exact ih.step (mem_image_of_mem _ hw) ⟨a,ha,rfl⟩ ⟨d,hd,rfl⟩
  have lift {u : Node} {t : ℝ} (h : Vary.Path (F.image (fun W => g '' W)) H (g x) u t) :
      ∃ d, g d = u ∧ Vary.Path F E x d t := by
    induction h with
    | start => exact ⟨x,rfl,.start⟩
    | step _ m ha hd ih =>
      obtain ⟨A,hw,rfl⟩ := mem_image.mp m
      obtain ⟨a,ha,rfl⟩ := ha
      obtain ⟨d,hd,rfl⟩ := hd
      obtain ⟨r,e,walk⟩ := ih
      have er := inj e
      subst r
      rw [← eq a,← eq d]
      exact ⟨d,rfl,walk.step hw ha hd⟩
  intro walk
  obtain ⟨a,e,h⟩ := lift walk
  exact inj e ▸ h

theorem Matches.metric (a : Matches D v F T) (M : Indexed D C F v R)
    (h : Placement D v n F p E) :
    SameTable n (Vary.distances F v E) (cornerDist T.faces n p) := by
  obtain ⟨g,c⟩ := a.code M
  intro i hi j hj
  unfold cornerDist Vary.distances travel
  rw [← c.cells_eq M a,← c.mark M hi,← c.mark M hj]
  congr 1
  ext s
  exact image_walk (c.injective M) (c.placed M h)

theorem Matches.original (a : Matches D v F T) (M : Indexed D C F v R)
    (same : ∀ i ≤ n, D (v i) = p i) :
    SameTable n (corners v) (cornerDist T.faces n p) := by
  have orig : Placement D v n F p D := ⟨same,(identical D v n F).2⟩
  intro i hi j hj
  rw [corners,← original_travel M]
  exact a.metric M orig i hi j hj

omit [MetricSpace X] in
theorem Matches.strict (a : Matches D v F T) : StrictFaces T.faces (D ∘ v) := by
  intro i j k ij jk m
  obtain ⟨W,hw,marks⟩ := a.every _ m
  obtain ⟨l,r,t,lr,rt,_,f⟩ := a.onFace W hw
  have h (d : ℕ) (hd : d ∈ ({l,r,t} : Finset ℕ)) : d = i ∨ d = j ∨ d = k := by
    simp only [mem_insert,mem_singleton] at hd
    obtain ⟨hl,hr,ht⟩ := f.bounds
    have dn : d ≤ n := by omega
    have u := (marks d dn).mp ((f.marks d dn).mpr hd)
    simpa only [mem_insert,mem_singleton] using u
  have x := h l (by simp)
  have y := h r (by simp)
  have z' := h t (by simp)
  have il : i = l := by omega
  have jr : j = r := by omega
  have kt : k = t := by omega
  rw [il,jr,kt]
  exact f.positive

theorem objective_congr {d e : Moments.Table} (h : SameTable n d e) (w : Moments.Table) :
    objective n w d = objective n w e := by
  apply sum_congr rfl
  intro ij m
  obtain ⟨lt,le⟩ := mem_pairs.mp m
  rw [h _ (lt.le.trans le) _ le]

theorem reverse_table {d e : Moments.Table} (h : SameTable n d e) : SameTable n e d :=
  fun i hi j hj => (h i hi j hj).symm

end UltrametricPotentials.Moments.Present
