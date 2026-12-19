import WSeam
/-! CAT(0) comparison in the intrinsic metric and simultaneous vertex extension. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Wolenski
open Set Intrinsic Moments Moments.Perturb
open scoped Classical
variable {R U V : Region} {h : Built R}

theorem convex_cell (h : Built R) (sub : U ⊆ R) (cv : Convex ℝ U) :
    Cell Pt.loc ((Pt.loc : Pt h → Plane) ⁻¹' U) := by
  constructor
  · intro a ha b hb
    exact straight_of_segment ((cv.segment_subset ha hb).trans sub)
  intro a ha b hb t ht
  have mem : lin (1-t) t a.loc b.loc ∈ U :=
    cv ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  exact ⟨⟨_,sub mem⟩,mem,rfl⟩

def Same (R U : Region) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, d R x y = d U x y

theorem piece (h : Built R) (u : Built U) (sub : U ⊆ R) (eq : Same R U) :
    Piece ((Pt.loc : Pt h → Plane) ⁻¹' U) := by
  induction u with
  | base _ _ _ cv => exact (convex_cell h sub cv).piece
  | @join U V u v ne cv i j =>
    have left := i (subset_union_left.trans sub) (fun x hx y hy =>
      (eq x (.inl hx) y (.inl hy)).trans (restrict_d u v ne cv hx hy))
    have right := j (subset_union_right.trans sub) (by
      intro x hx y hy
      rw [eq x (.inr hx) y (.inr hy),union_comm]
      exact restrict_d v u (by rwa [inter_comm]) (by rwa [inter_comm]) hx hy)
    apply left.glue right
    have e := convex_cell h (inter_subset_left.trans (subset_union_left.trans sub)) cv
    constructor
    · intro a ha b hb
      have c := (compact_part h (.base _ (u.compact.inter v.compact) ne cv)
        (inter_subset_left.trans (subset_union_left.trans sub)))
      obtain ⟨w,l,r⟩ := id ne
      obtain ⟨p,hp,best⟩ := c.exists_isMinOn ⟨⟨w,sub (.inl l)⟩,l,r⟩
        (f := fun z => dist a z + dist z b)
        ((continuous_const.dist continuous_id).add (continuous_id.dist continuous_const)).continuousOn
      refine ⟨p,hp,le_antisymm (dist_triangle _ _ _) ?_⟩
      change _ ≤ d R a.loc b.loc
      rw [eq _ (.inl ha) _ (.inr hb)]
      apply le_csInf ((u.join v ne cv).finite (.inl ha) (.inr hb))
      intro L path
      obtain ⟨z,hz,le⟩ := Cost.split u.compact v.compact ha hb path
      let q : Pt h := ⟨z,sub (.inl hz.1)⟩
      apply le_trans (show dist a p + dist p b ≤ dist a q + dist q b from best (show q.loc ∈ U ∩ V from hz))
      change d R a.loc z + d R z b.loc ≤ L
      rwa [eq _ (.inl ha) _ (.inl hz.1),eq _ (.inl hz.1) _ (.inr hb)]
    intro a ha b hb t ht
    obtain ⟨z,hz,m,_⟩ := e.piece a ha b hb t ht
    exact ⟨z,hz,m⟩

def cat (h : Built R) : CAT (Pt h) := by
  have e := piece h h (Subset.refl _) (fun _ _ _ _ => rfl)
  rw [show (Pt.loc : Pt h → Plane) ⁻¹' R = univ from eq_univ_of_forall fun x => x.mem] at e
  exact e.toCAT

/-- A mark set must include every failure of local convexity. -/
def Corners (R : Region) (C : Finset Plane) : Prop :=
  ∀ z ∈ R, z ∉ C → ∃ r : ℝ, 0 < r ∧ Convex ℝ (R ∩ Metric.ball z r)

variable {C : Finset Plane}

def vertex (h : Built R) (inside : ∀ x ∈ C, x ∈ R) (i : C) : Pt h := ⟨i.val,inside _ i.property⟩

theorem charts (h : Built R) (inside : ∀ x ∈ C, x ∈ R) (cover : Corners R C) :
    FlatCharts Pt.loc (Finset.univ.image (vertex h inside)) := by
  refine ⟨loc_cont,?_⟩
  intro z hz
  have out : z.loc ∉ C := fun m => hz (Finset.mem_image.mpr ⟨⟨z.loc,m⟩,Finset.mem_univ _,rfl⟩)
  obtain ⟨r,pos,cv⟩ := cover z.loc z.mem out
  refine ⟨r,pos,fun a b ha hb => straight_of_segment ?_⟩
  exact (cv.segment_subset ⟨a.mem,(loc_short a z).trans_lt ha⟩
    ⟨b.mem,(loc_short b z).trans_lt hb⟩).trans inter_subset_left

/-- Only unbroken visible pairs need be tested. In particular this
excludes a chord passing through another marked vertex. -/
def Test (R : Region) (C : Finset Plane) (a b : Plane) : Prop :=
  segment ℝ a b ⊆ R ∧ ∀ c ∈ C, c ∈ segment ℝ a b → c = a ∨ c = b

theorem visible {A : Finset (Pt h)} (dev : Development Pt.loc A)
    {a b : Pt h} (s : Straight Pt.loc a b) : segment ℝ a.loc b.loc ⊆ R := by
  intro z hz
  obtain ⟨t,ht,rfl⟩ := EligibleGraph.mem_segment_iff.mp hz
  change lin (1-t) t a.loc b.loc ∈ R
  exact (developed_segment dev (cat h) s ht) ▸ (cat h |>.seg a b t).mem

theorem inside_between {a b w : Pt h} (s : Straight Pt.loc a b)
    (sub : segment ℝ a.loc b.loc ⊆ R) (m : w.loc ∈ segment ℝ a.loc b.loc)
    (l : w.loc ≠ a.loc) (r : w.loc ≠ b.loc) : Between a w b := by
  refine ⟨fun e => l (congrArg Pt.loc e),fun e => r (congrArg Pt.loc e),?_⟩
  have cv := convex_segment (𝕜 := ℝ) a.loc b.loc
  have co := convex_cell h sub cv
  have ha : a.loc ∈ segment ℝ a.loc b.loc := left_mem_segment _ _ _
  have hb : b.loc ∈ segment ℝ a.loc b.loc := right_mem_segment _ _ _
  have le (x y : Pt h) (st : Straight Pt.loc x y) : dist x y = length x.loc y.loc :=
    (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp ((Eq.symm st).trans (length_sq _ _).symm)
  rw [le a b s,le a w (co.1 a ha w m),le w b (co.1 w m b hb)]
  obtain ⟨t,ht,et⟩ := EligibleGraph.mem_segment_iff.mp m
  have e := segment_length a.loc b.loc ht.1
  have f := segment_length a.loc b.loc ht.2
  change point a.loc b.loc t = w.loc at et
  rw [et,show point a.loc b.loc 0 = a.loc by simp [point,lin]] at e
  rw [et,show point a.loc b.loc 1 = b.loc by simp [point,lin]] at f
  rw [e,f]; ring

variable {Y : Type*} [MetricSpace Y]

theorem pairs {X : Type*} [MetricSpace X] (A : Finset X) (g : A → Y)
    (short : ∀ i j : A, (¬ ∃ k : A, Between i.val k.val j.val) →
      dist (g i) (g j) ≤ dist i.val j.val) :
    ∀ i j : A, dist (g i) (g j) ≤ dist i.val j.val := by
  intro a b
  by_contra bad
  let T := (Finset.univ : Finset (A × A)).filter fun p =>
    ¬ dist (g p.1) (g p.2) ≤ dist p.1.val p.2.val
  have mem {i j : A} (no : ¬ dist (g i) (g j) ≤ dist i.val j.val) :
      (i,j) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,no⟩
  obtain ⟨⟨p,q⟩,hpq,hm⟩ := T.exists_min_image
    (fun z => dist z.1.val z.2.val) ⟨(a,b),mem bad⟩
  have no : ¬ dist (g p) (g q) ≤ dist p.val q.val := (Finset.mem_filter.mp hpq).2
  obtain ⟨k,u,w,eq⟩ := not_not.mp (mt (short p q) no)
  have left : dist (g p) (g k) ≤ dist p.val k.val := by
    by_contra n
    have m : dist p.val q.val ≤ dist p.val k.val := hm (p,k) (mem n)
    linarith only [m,eq,dist_pos.mpr w]
  have right : dist (g k) (g q) ≤ dist k.val q.val := by
    by_contra n
    have m : dist p.val q.val ≤ dist k.val q.val := hm (k,q) (mem n)
    linarith only [m,eq,dist_pos.mpr u.symm]
  apply no
  rw [eq]
  exact (dist_triangle (g p) (g k) (g q)).trans (add_le_add left right)

variable [Nonempty Y] [CompactSpace Y]

theorem extend (h : Built R) (inside : ∀ x ∈ C, x ∈ R) (cover : Corners R C)
    (G : CAT Y) (g : Plane → Y)
    (short : ∀ a ∈ C, ∀ b ∈ C, Test R C a b → dist (g a) (g b) ≤ d R a b) :
    ∃ f : Plane → Y, (∀ a ∈ C, f a = g a) ∧
      ∀ a ∈ R, ∀ b ∈ R, dist (f a) (f b) ≤ d R a b := by
  let A := Finset.univ.image (vertex h inside)
  have mark (a : Pt h) : a ∈ A ↔ a.loc ∈ C := by
    constructor
    · intro m; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m; exact i.property
    intro m; exact Finset.mem_image.mpr ⟨⟨a.loc,m⟩,Finset.mem_univ _,rfl⟩
  have dev := (charts h inside cover).development (cat h)
  let u := fun i : A => g i.val.loc
  have lip : ∀ i j : A, dist (u i) (u j) ≤ dist i.val j.val := by
    apply pairs
    intro i j no
    have st : Straight Pt.loc i.val j.val := by
      by_contra bad
      obtain ⟨w,hw,e⟩ := dev.bend _ _ bad
      exact no ⟨⟨w,hw⟩,e⟩
    have sub := visible dev st
    apply short _ ((mark _).mp i.property) _ ((mark _).mp j.property)
    refine ⟨sub,?_⟩
    intro c hc m
    by_contra! bad
    let w : Pt h := ⟨c,inside _ hc⟩
    exact no ⟨⟨w,(mark w).mpr hc⟩,inside_between st sub m bad.1 bad.2⟩
  obtain ⟨f,hf,le⟩ := intrinsic_extension (cat h) G dev (Finset.Subset.refl A) u lip
  let F := fun x => if mx : x ∈ R then f ⟨x,mx⟩ else g x
  refine ⟨F,?_,?_⟩
  · intro a ha
    dsimp [F]; rw [dif_pos (inside _ ha)]
    exact hf ⟨⟨a,inside _ ha⟩,(mark _).mpr ha⟩
  intro a ha b hb
  dsimp [F]; rw [dif_pos ha,dif_pos hb]; exact le _ _
end UltrametricPotentials.Wolenski
