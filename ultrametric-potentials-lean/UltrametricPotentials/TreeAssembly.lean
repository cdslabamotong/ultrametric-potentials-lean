import TreeCorners

/-!
# Draft 8, Section 6.4, Task E4

Assemble each component and apply the intrinsic disk theorem. No
compatibility across different components is assumed. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Assembly
open Delaunay Dual Finset
open scoped Classical
variable {n : ℕ} {p : Sites n} {b : Table n} {F : Finset (Set (Fin n))}
  {A B C X Y : Face F} {i j k x y : Fin n} {U W Z : Finset (Face F)}
open Moments.Reduce Moments.Flip Moments.Collapse Moments.Present
variable {L R P : Arm (Fin n)}
variable {ι : ℕ → Fin n} {l m r s t N : ℕ} {K H : Faces} {I J : Finset ℕ} {T : Pattern N}
open Moments.Perturb Moments.Vary Moments.Realize

theorem of_forest (hb : IsBottleneck p b) (u : Triangulates p F)
    (ac : (retained p b F).IsAcyclic) (D : (retained p b F).ConnectedComponent) :
    ∃ (N : ℕ) (T : Pattern N) (ι : ℕ → Fin n), Sheet p b D.supp.toFinset T ι := by
  obtain ⟨A,m,i,j,a,d⟩ := base_exists u ac D
  have t := root_component D m a d
  obtain ⟨P,v⟩ := t.assemble hb u ac
  exact number v ⟨A,t.piece.root⟩ (d.cut hb a)

/-- Every retained triangle tree gives a positive abstract polygonal disk. -/
theorem task_E4 (hp : Function.Injective p) (hb : IsBottleneck p b)
    (u : Triangulates p F) (keep : Retains F p b)
    (D : (retained p b F).ConnectedComponent) :
    ∃ (N : ℕ) (T : Pattern N) (ι : ℕ → Fin n), Sheet p b D.supp.toFinset T ι :=
  of_forest hb u (task_E3 hp hb u keep) D

theorem plane_disks (hp : Function.Injective p) (span : Spans p) :
    ∃ (b : Table n) (F : Finset (Set (Fin n))), IsBottleneck p b ∧
      EligibleGraph.PlaneGraph p b ∧ Triangulates p F ∧ EmptyCircles p F ∧
      Retains F p b ∧ (retained p b F).IsAcyclic ∧
      ∀ D : (retained p b F).ConnectedComponent,
        ∃ (N : ℕ) (T : Pattern N) (ι : ℕ → Fin n), Sheet p b D.supp.toFinset T ι := by
  obtain ⟨b,F,hb,pl,u,empty,keep,ac⟩ := plane_forest hp span
  exact ⟨b,F,hb,pl,u,empty,keep,ac,of_forest hb u ac⟩

/-- One probability map per sheet. This interface exposes the traces at
all eligible side occurrences, including ones with repeated endpoint labels
elsewhere on the boundary. -/
structure LocalWeights (p : Sites n) (b : Table n) (T : Pattern N) (ι : ℕ → Fin n)
    (φ : T.boundary.Space (p ∘ ι) → Weights n) : Prop where
  nonneg : ∀ x k, 0 ≤ φ x k
  total : ∀ x, ∑ k, φ x k = 1
  mark : ∀ i ≤ N, φ (projection T.boundary (p ∘ ι) (corner i)) = vertex (ι i)
  trace : ∀ s t, Directed T.faces s t → Eligible p b (ι s) (ι t) →
    ∀ r ∈ Set.Icc (0:ℝ) 1, φ (projection T.boundary (p ∘ ι) (edgePoint s t r)) =
      lineWeights (ι s) (ι t) r
  continuous : Continuous φ
  bound : ∀ x y, cutNorm b (φ x - φ y) ≤ (2 / Real.sqrt 3) * dist x y

theorem Sheet.coordinates (h : Sheet p b U T ι) (hp : Function.Injective p)
    (hb : IsBottleneck p b) : ∃ φ, LocalWeights p b T ι φ := by
  have big : 2 ≤ n := by
    have sz := T.size
    obtain ⟨I,a,_,_⟩ := T.boundary.successive 0 (by omega)
    obtain ⟨x,y,w,_,d,f,_,rfl⟩ := T.split.face a
    have q : 0 < Moments.area (p (ι x)) (p (ι y)) (p (ι w)) := h.positive x y w d f a
    have ne : ι x ≠ ι y := by intro eq; rw [eq,Moments.repeatPair] at q; exact lt_irrefl _ q
    have v : 1 < (univ : Finset (Fin n)).card :=
      one_lt_card.mpr ⟨_,mem_univ _,_,mem_univ _,ne⟩
    rwa [card_fin] at v
  let D : LabelMetric n := ⟨b,big,hb.toUltra hp⟩
  let lab : Fin (N+1) → Fin n := fun i => ι i.val
  obtain ⟨φ,q,ct,bound⟩ := disk_coordinates (T:=T) (D:=D) (lab:=lab) h.positive.weak
    (fun i j => corner_lower T ι hb (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt))
  refine ⟨φ,q.nonneg,q.total,?_,?_,ct,bound⟩
  · intro i hi
    simpa only [lab,index,min_eq_left hi] using q.mark i hi
  intro s t d e r hr
  have rim := (h.rim_iff hb d).mpr (.inl e)
  obtain ⟨I,a,v⟩ := d
  have hs := (T.split.indices a v.ends.1).2
  have ht := (T.split.indices a v.ends.2.1).2
  have tight : (s,t) ∈ tightRim T (p ∘ ι) D lab := by
    refine ⟨rim,?_⟩
    change cornerDist T.faces N (p ∘ ι) s t = occurrenceCosts D lab s t
    rw [rim_distance T _ rim,site_length]
    simpa only [occurrenceCosts,costs,D,lab,index,min_eq_left hs,min_eq_left ht,
      Function.comp_apply] using ((eligible_iff_length hb).mp e).2
  simpa only [lab,index,min_eq_left hs,min_eq_left ht] using q.trace s t rim tight r hr

theorem component_coordinates (hp : Function.Injective p) (hb : IsBottleneck p b)
    (u : Triangulates p F) (keep : Retains F p b)
    (D : (retained p b F).ConnectedComponent) :
    ∃ (N : ℕ) (T : Pattern N) (ι : ℕ → Fin n), Sheet p b D.supp.toFinset T ι ∧
      ∃ φ, LocalWeights p b T ι φ := by
  obtain ⟨N,T,ι,h⟩ := task_E4 hp hb u keep D
  exact ⟨N,T,ι,h,h.coordinates hp hb⟩

end UltrametricPotentials.Assembly
