import NetPaths
/-! Subdivide finite unions of segments at terminals and at one witness
for each nonempty intersection, including overlaps and endpoints. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace UltrametricPotentials.Network
open Finset
open scoped Classical
variable {n m : ℕ} {b : Table n} {i j k : Fin n} {r : ℝ}

abbrev Edges := Finset (Plane × Plane)
variable {x y z : Plane} {E F : Edges}

theorem follows (sub : E ⊆ F) (h : linked E x y) : linked F x y :=
  Relation.ReflTransGen.mono (fun _ _ e => e.imp (fun a => sub a) (fun a => sub a)) h

theorem backwards (h : linked E x y) : linked E y x :=
  Relation.ReflTransGen.symmetric (show Symmetric (fun a c => (a,c) ∈ E ∨ (c,a) ∈ E)
    from fun _ _ a => a.symm) h

theorem union_cost (E F : Edges) :
    length euclidean (E ∪ F) ≤ length euclidean E + length euclidean F := by
  unfold length
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => e_nonneg _ _)

/-- Connect the selected points on a parametrized portion of one segment. -/
theorem split_line (x y : Plane) (Z : Finset Plane) (l h : ℝ) (le : l ≤ h) :
    ∃ F : Edges, length euclidean F ≤ (h-l)*euclidean x y ∧
      linked F (interpolate x y l) (interpolate x y h) ∧
      ∀ t ∈ Set.Icc l h, interpolate x y t ∈ Z →
        linked F (interpolate x y l) (interpolate x y t) := by
  induction Z using Finset.induction_on generalizing l h with
  | empty =>
    refine ⟨{(interpolate x y l,interpolate x y h)},?_,.single (.inl (mem_singleton_self _)),?_⟩
    · simp [length,Hull.parameter_length x y le]
    simp
  | @insert z Z _ ih =>
    by_cases m : ∃ t ∈ Set.Icc l h, interpolate x y t = z
    · obtain ⟨t,ht,rfl⟩ := m
      obtain ⟨A,ac,at',am⟩ := ih l t ht.1
      obtain ⟨B,bc,bt,bm⟩ := ih t h ht.2
      have subs : A ⊆ A ∪ B := subset_union_left
      have subr : B ⊆ A ∪ B := subset_union_right
      have at'' := follows subs at'
      refine ⟨A ∪ B,(union_cost A B).trans ((add_le_add ac bc).trans_eq (by ring)),
        at''.trans (follows subr bt),?_⟩
      intro s hs mem
      rcases mem_insert.mp mem with e|a
      · rw [e]; exact at''
      rcases le_total s t with st|ts
      · exact follows subs (am s ⟨hs.1,st⟩ a)
      exact at''.trans (follows subr (bm s ⟨ts,hs.2⟩ a))
    obtain ⟨A,ac,at',am⟩ := ih l h le
    exact ⟨A,ac,at',fun t ht a => am t ht
      ((mem_insert.mp a).resolve_left fun e => m ⟨t,ht,e⟩)⟩

def bar (e : Plane × Plane) := segment ℝ e.1 e.2
def wire (E : Edges) : Set Plane := ⋃ e ∈ (↑E : Set (Plane × Plane)), bar e

theorem split_all (E : Edges) (Z : Finset Plane) :
    ∃ F : Edges, length euclidean F ≤ length euclidean E ∧
      ∀ e ∈ E, ∀ z ∈ Z, z ∈ bar e → linked F e.1 z := by
  induction E using Finset.induction_on with
  | empty => exact ⟨∅,le_rfl,by simp⟩
  | @insert e E out ih =>
    obtain ⟨A,ac,am⟩ := ih
    obtain ⟨B,bc,_,bm⟩ := split_line e.1 e.2 Z 0 1 zero_le_one
    rw [sub_zero,one_mul] at bc
    refine ⟨B ∪ A,(union_cost B A).trans ((add_le_add bc ac).trans_eq ?_),?_⟩
    · rw [length,length,sum_insert out]
    intro f m z hz inbar
    rcases mem_insert.mp m with rfl|he
    · obtain ⟨t,ht,rfl⟩ := EligibleGraph.mem_segment_iff.mp inbar
      have eq : interpolate f.1 f.2 0 = f.1 := by simp [interpolate]
      have a := bm t ht hz
      rw [eq] at a
      exact follows subset_union_left a
    exact follows subset_union_right (am f he z hz inbar)

theorem distribute (E : Edges) (T : Finset Plane) (conn : IsPreconnected (wire E))
    (cover : (↑T : Set Plane) ⊆ wire E) :
    ∃ F : Edges, Spans T F ∧ length euclidean F ≤ length euclidean E := by
  let meet (a : (Plane × Plane) × (Plane × Plane)) : Plane :=
    if h : (bar a.1 ∩ bar a.2).Nonempty then h.choose else (0,0)
  let Z := T ∪ (E ×ˢ E).image meet
  obtain ⟨F,cost,hit⟩ := split_all E Z
  have touch (a d : Plane × Plane) (ha : a ∈ E) (hd : d ∈ E)
      (m : (bar a ∩ bar d).Nonempty) : linked F a.1 d.1 := by
    have z : meet (a,d) ∈ Z :=
      mem_union_right _ (mem_image_of_mem meet (mem_product.mpr ⟨ha,hd⟩))
    have h : meet (a,d) ∈ bar a ∩ bar d := by simpa only [meet,dif_pos m] using m.choose_spec
    exact (hit a ha _ z h.1).trans (backwards (hit d hd _ z h.2))
  refine ⟨F,paths_iff.mpr ?_,cost⟩
  intro x hx y hy
  by_contra no
  let A := E.filter fun e => linked F x e.1
  let B := E.filter fun e => ¬linked F x e.1
  have closed (D : Edges) : IsClosed (wire D) :=
    D.finite_toSet.isClosed_biUnion fun e _ => Collinear.segment_closed _ _
  have sub : wire E ⊆ wire A ∪ wire B := by
    intro w hw
    obtain ⟨a,m,e⟩ := Set.mem_iUnion₂.mp hw
    by_cases h : linked F x a.1
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨a,mem_filter.mpr ⟨m,h⟩,e⟩)
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨a,mem_filter.mpr ⟨m,h⟩,e⟩)
  obtain ⟨a,ha,ax⟩ := Set.mem_iUnion₂.mp (cover hx)
  obtain ⟨d,hd,dy⟩ := Set.mem_iUnion₂.mp (cover hy)
  have xa := backwards (hit a ha x (mem_union_left _ hx) ax)
  have xd : ¬linked F x d.1 := fun h => no (h.trans (hit d hd y (mem_union_left _ hy) dy))
  have ax' : x ∈ wire A := Set.mem_iUnion₂.mpr ⟨a,mem_filter.mpr ⟨ha,xa⟩,ax⟩
  have dy' : y ∈ wire B := Set.mem_iUnion₂.mpr ⟨d,mem_filter.mpr ⟨hd,xd⟩,dy⟩
  obtain ⟨w,_,wa,wb⟩ := isPreconnected_closed_iff.mp conn _ _ (closed A) (closed B) sub
    ⟨x,cover hx,ax'⟩ ⟨y,cover hy,dy'⟩
  obtain ⟨f,hf,wf⟩ := Set.mem_iUnion₂.mp wa
  obtain ⟨g,hg,wg⟩ := Set.mem_iUnion₂.mp wb
  obtain ⟨fE,xf⟩ := mem_filter.mp (show f ∈ A from hf)
  obtain ⟨gE,xg⟩ := mem_filter.mp (show g ∈ B from hg)
  exact xg (xf.trans (touch f g fE gE ⟨w,wf,wg⟩))

theorem segments_bound (hn : 2 ≤ n) (p : Sites n) (hp : Function.Injective p)
    (E : Edges) (conn : IsPreconnected (wire E)) (cover : ∀ i, p i ∈ wire E) :
    Real.sqrt 3 / 2 * M p ≤ ∑ e ∈ E, euclidean e.1 e.2 := by
  have sub : (↑(univ.image p) : Set Plane) ⊆ wire E := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact cover i
  obtain ⟨F,sp,c⟩ := distribute E _ conn sub
  exact (network_bound hn hp F sp).trans c

end UltrametricPotentials.Network
