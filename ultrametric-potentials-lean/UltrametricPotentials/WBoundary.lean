import WRegions
import WComparison
import DualStar
/-! A filled simple polygon as a closed topological disk in the plane
with its boundary covered by ordinary noncrossing straight edges. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Wolenski
open Set
open scoped Classical
variable {R U : Region} {C : Finset Plane}

abbrev square : Region := I ×ˢ I
def Disk (R : Region) := Nonempty (↥square ≃ₜ ↥R)

private theorem total {U V : Region} (f : ↥U ≃ₜ ↥V) :
    ∃ g : Plane → Plane, ContinuousOn g U ∧ ∀ x : U, g x.val = (f x).val := by
  let g := fun x => if m : x ∈ U then (f ⟨x,m⟩).val else x
  have eq : U.restrict g = fun x : U => (f x).val := by
    funext x; simp [Set.restrict,g,x.property]
  exact ⟨g,continuousOn_iff_continuous_restrict.mpr (by
    rw [eq]; exact continuous_subtype_val.comp f.continuous),fun x => congrFun eq x⟩

theorem Disk.basic (disk : Disk R) : IsCompact R ∧ IsConnected R ∧ Contracts R := by
  obtain ⟨f⟩ := disk
  obtain ⟨g,cg,ge⟩ := total f
  obtain ⟨j,cj,je⟩ := total f.symm
  have gm : MapsTo g square R := by
    intro x hx; rw [ge ⟨x,hx⟩]; exact (f _).property
  have jm : MapsTo j R square := by
    intro x hx; rw [je ⟨x,hx⟩]; exact (f.symm _).property
  have inv (x) (hx : x ∈ R) : g (j x) = x := by
    rw [je ⟨x,hx⟩,ge,f.apply_symm_apply]
  have im : g '' square = R := Subset.antisymm gm.image_subset
    fun x hx => ⟨_,jm hx,inv x hx⟩
  have c : IsCompact square := isCompact_Icc.prod isCompact_Icc
  have cv : Convex ℝ square := (convex_Icc _ _).prod (convex_Icc _ _)
  have orig : (0 : Plane) ∈ square := ⟨⟨le_rfl,zero_le_one⟩,⟨le_rfl,zero_le_one⟩⟩
  have conn : IsConnected square := ⟨⟨_,orig⟩,cv.isPreconnected⟩
  refine ⟨im ▸ c.image_of_continuousOn cg,im ▸ conn.image g cg,?_⟩
  let F := fun p : ℝ × Plane => p.1 • j p.2
  have cf : ContinuousOn F (I ×ˢ R) :=
    continuousOn_fst.smul (cj.comp' continuousOn_snd fun _ m => m.2)
  have mf : MapsTo F (I ×ˢ R) square := by
    intro p hp
    simpa only [smul_zero,zero_add] using cv orig (jm hp.2)
      (sub_nonneg.mpr hp.1.2) hp.1.1 (sub_add_cancel _ _)
  exact ⟨g ∘ F,g 0,cg.comp cf mf,gm.comp mf,fun _ _ => by simp [F],
    fun x h => by simp [F,inv x h]⟩

/- A relatively open patch of a disk cannot embed in one line. Two
opposite routes around a small rectangle would share an intermediate
coordinate. This also gives density of the interior for a finite border. -/
private theorem no_injection (K : Region) (cv : Convex ℝ K) (f : Plane → ℝ)
    (cf : ContinuousOn f K) (inj : InjOn f K)
    {x y : Plane} (a : x ∈ K) (b : y ∈ K)
    (c : (x.1,y.2) ∈ K) (d : (y.1,x.2) ∈ K)
    (e : x.1 ≠ y.1) (g : x.2 ≠ y.2) : False := by
  have ne := fun h : f x = f y => e (congrArg Prod.fst (inj a b h))
  let v := (f x + f y)/2
  have route (z : Plane) (hz : z ∈ K) :
      ∃ p ∈ segment ℝ x z ∪ segment ℝ z y, f p = v := by
    have con := IsPreconnected.union z (right_mem_segment ℝ x z) (left_mem_segment ℝ z y)
      (Dual.segment_connected x z) (Dual.segment_connected z y)
    have ct := cf.mono (union_subset (cv.segment_subset a hz) (cv.segment_subset hz b))
    have l : x ∈ segment ℝ x z ∪ segment ℝ z y := .inl (left_mem_segment _ _ _)
    have r : y ∈ segment ℝ x z ∪ segment ℝ z y := .inr (right_mem_segment _ _ _)
    rcases le_total (f x) (f y) with h|h
    · exact con.intermediate_value l r ct (show v ∈ Icc (f x) (f y) from
        ⟨by unfold v; linarith,by unfold v; linarith⟩)
    exact con.intermediate_value r l ct (show v ∈ Icc (f y) (f x) from
      ⟨by unfold v; linarith,by unfold v; linarith⟩)
  obtain ⟨p,hp,pv⟩ := route _ c
  obtain ⟨q,hq,qv⟩ := route _ d
  have eq := inj (union_subset (cv.segment_subset a c) (cv.segment_subset c b) hp)
    (union_subset (cv.segment_subset a d) (cv.segment_subset d b) hq) (pv.trans qv.symm)
  subst q
  have first (r s : Plane) (m : p ∈ segment ℝ r s) (l : r.1 = s.1) : p.1 = r.1 := by
    obtain ⟨t,_,rfl⟩ := EligibleGraph.mem_segment_iff.mp m
    simp only [interpolate,l]; ring
  have second (r s : Plane) (m : p ∈ segment ℝ r s) (l : r.2 = s.2) : p.2 = r.2 := by
    obtain ⟨t,_,rfl⟩ := EligibleGraph.mem_segment_iff.mp m
    simp only [interpolate,l]; ring
  rcases hp with h|h <;> rcases hq with j|j
  · have ex : p = x := Prod.ext (first _ _ h rfl) (second _ _ j rfl)
    apply ne; rw [ex] at pv; unfold v at pv; linarith
  · exact e ((first _ _ h rfl).symm.trans (first (y.1,x.2) y j rfl))
  · exact g ((second _ _ j rfl).symm.trans (second (x.1,y.2) y h rfl))
  have ey : p = y := Prod.ext (first (y.1,x.2) y j rfl) (second (x.1,y.2) y h rfl)
  apply ne; rw [ey] at pv; unfold v at pv; linarith

theorem Disk.escape (disk : Disk R) (l : Line) (o : IsOpen U) (n : (U ∩ R).Nonempty) :
    ∃ z ∈ U ∩ R, l.val z ≠ 0 := by
  by_contra! bad
  obtain ⟨f⟩ := disk
  obtain ⟨g,cg,ge⟩ := total f
  obtain ⟨p,hp,mp⟩ := n
  let x := (f.symm ⟨p,mp⟩).val
  have hx : x ∈ square := (f.symm ⟨p,mp⟩).property
  have gx : g x = p := by unfold x; rw [ge,f.apply_symm_apply]
  obtain ⟨ε,pos,sub⟩ := Metric.isOpen_iff.mp o (g x) (gx.symm ▸ hp)
  obtain ⟨δ,d,m⟩ := Metric.continuousOn_iff.mp cg x hx ε pos
  let K := square ∩ Metric.ball x δ
  have close (y) (hy : y ∈ K) : g y ∈ l.wall := by
    have mem : g y ∈ R := by rw [ge ⟨y,hy.1⟩]; exact (f _).property
    exact bad _ ⟨sub (m y hy.1 hy.2),mem⟩
  have inj : InjOn (l.read ∘ g) K := by
    intro u hu v hv e
    have eq := l.unique (close u hu) (close v hv) e
    rw [ge ⟨u,hu.1⟩,ge ⟨v,hv.1⟩] at eq
    exact congrArg Subtype.val (f.injective (Subtype.ext eq))
  have diff (t : ℝ) (h : t ∈ I) : ∃ s ∈ I, dist s t < δ ∧ t ≠ s := by
    let w : ℝ := if t = 0 then 1 else 0
    have wt : t ≠ w := by by_cases e : t = 0 <;> simp [w,e]
    have wi : w ∈ I := by unfold w; split <;> simp [I]
    · obtain ⟨s,ms,bs⟩ := (closure_inter_open_nonempty_iff Metric.isOpen_ball).mp
        (show (closure (openSegment ℝ t w) ∩ Metric.ball t δ).Nonempty from
          ⟨t,segment_subset_closure_openSegment (left_mem_segment _ _ _),Metric.mem_ball_self d⟩)
      refine ⟨s,(convex_Icc _ _).openSegment_subset h wi ms,bs,?_⟩
      obtain ⟨a,b,_,pb,ab,e⟩ := ms
      simp only [smul_eq_mul] at e
      intro ts
      have l : b * (w - t) = 0 := by linear_combination e - ts - t * ab
      exact mul_ne_zero pb.ne' (sub_ne_zero.mpr wt.symm) l
  obtain ⟨u,mu,du,nu⟩ := diff x.1 hx.1
  obtain ⟨v,mv,dv,nv⟩ := diff x.2 hx.2
  have cv : Convex ℝ square := (convex_Icc _ _).prod (convex_Icc _ _)
  apply no_injection K (cv.inter (Dual.convex_box x δ)) (l.read ∘ g)
    ((show Continuous l.read by unfold Line.read; fun_prop).comp_continuousOn
      (cg.mono inter_subset_left)) inj (x := x) (y := (u,v)) ⟨hx,Metric.mem_ball_self d⟩
      _ _ _ nu nv
  · exact ⟨⟨mu,mv⟩,by rw [Metric.mem_ball,Prod.dist_eq]; exact max_lt du dv⟩
  · exact ⟨⟨hx.1,mv⟩,by simp [Metric.mem_ball,Prod.dist_eq,d,dv,max_lt_iff]⟩
  exact ⟨⟨mu,hx.2⟩,by simp [Metric.mem_ball,Prod.dist_eq,d,du,max_lt_iff]⟩

theorem Disk.full (disk : Disk R) {T : Finset Line} (b : Border T R) :
    R ⊆ closure (interior R) := by
  have free (F : Finset Line) (V : Region) (o : IsOpen V) (n : (V ∩ R).Nonempty) :
      ∃ x ∈ V ∩ R, ∀ l ∈ F, l.val x ≠ 0 := by
    induction F using Finset.induction_on generalizing V with
    | empty => obtain ⟨x,hx⟩ := n; exact ⟨x,hx,by simp⟩
    | @insert l F _ ih =>
      obtain ⟨x,⟨vx,m⟩,e⟩ := disk.escape l o n
      obtain ⟨y,⟨⟨vy,w⟩,p⟩,q⟩ := ih (V ∩ {z | l.val z ≠ 0})
        (o.inter (isOpen_ne_fun l.cont continuous_const)) ⟨x,⟨vx,e⟩,m⟩
      exact ⟨y,⟨vy,p⟩,by simpa using And.intro (show l.val y ≠ 0 from w) q⟩
  intro x hx
  rw [mem_closure_iff]
  intro V o hv
  obtain ⟨y,⟨m,w⟩,e⟩ := free T V o ⟨x,hv,hx⟩
  refine ⟨y,m,?_⟩
  apply Classical.byContradiction; intro no
  obtain ⟨l,r,eq⟩ := b y ⟨subset_closure w,no⟩
  exact e l r eq

abbrev Edge := Plane × Plane
def edge (e : Edge) := segment ℝ e.1 e.2

theorem edge_compact (e : Edge) : IsCompact (edge e) := by
  have eq : edge e = interpolate e.1 e.2 '' I := by
    ext x; exact EligibleGraph.mem_segment_iff
  rw [eq]; exact isCompact_Icc.image (Dual.along_continuous _ _)

theorem edge_line (e : Edge) : ∃ l : Line, edge e ⊆ l.wall := by
  rcases e with ⟨x,y⟩
  by_cases n : x = y
  · subst y
    refine ⟨⟨1,0,-x.1,.inl one_ne_zero⟩,?_⟩
    simp [edge,Line.wall,Line.val]
  let a := y.2 - x.2
  let b := x.1 - y.1
  have ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! bad
    exact n (Prod.ext (sub_eq_zero.mp bad.2) (sub_eq_zero.mp bad.1).symm)
  let l : Line := ⟨a,b,-a*x.1-b*x.2,ne⟩
  refine ⟨l,?_⟩
  intro z hz
  obtain ⟨t,_,rfl⟩ := EligibleGraph.mem_segment_iff.mp hz
  change l.val (interpolate x y t) = 0
  simp only [l,Line.val,a,b,interpolate]; ring

/-- Boundary edges may be subdivided. Even superfluous marked sites are
permitted. Off the marks, at most one edge of the presentation occurs. -/
structure Polygon (R : Region) (C : Finset Plane) : Prop where
  disk : Disk R
  inside : ∀ x ∈ C, x ∈ R
  edges : ∃ E : Finset Edge, (∀ x ∈ frontier R, ∃ e ∈ E, x ∈ edge e) ∧
    ∀ e ∈ E, ∀ f ∈ E, e ≠ f → ∀ x ∈ edge e ∩ edge f, x ∈ C

theorem Polygon.region (h : Polygon R C) : Filled R := by
  obtain ⟨a,b,c⟩ := h.disk.basic
  obtain ⟨E,m,_⟩ := h.edges
  choose l s using edge_line
  suffices br : Border (E.image l) R from ⟨a,b,c,h.disk.full br,E.image l,br⟩
  intro x hx
  obtain ⟨e,p,q⟩ := m x hx
  exact ⟨_,Finset.mem_image_of_mem l p,s e q⟩

theorem Polygon.local_line (h : Polygon R C) {x : Plane} (out : x ∉ C) :
    ∃ (r : ℝ) (l : Line), 0 < r ∧ ∀ y ∈ Metric.ball x r, y ∈ frontier R → l.val y = 0 := by
  obtain ⟨E,m,n⟩ := h.edges
  let F := E.filter fun e => x ∉ edge e
  let S := ⋃ e ∈ F, edge e
  have cs : IsClosed S := isClosed_biUnion_finset fun e _ => (edge_compact e).isClosed
  have outside : x ∈ Sᶜ := by
    intro a
    obtain ⟨e,me⟩ := mem_iUnion.mp a
    obtain ⟨b,w⟩ := mem_iUnion.mp me
    exact (Finset.mem_filter.mp b).2 w
  obtain ⟨r,pos,sub⟩ := Metric.isOpen_iff.mp cs.isOpen_compl x outside
  have hit (y) (hy : y ∈ Metric.ball x r) (e) (he : e ∈ E) (p : y ∈ edge e) : x ∈ edge e := by
    by_contra no
    exact sub hy (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨he,no⟩,p⟩⟩)
  by_cases exists_edge : ∃ e ∈ E, x ∈ edge e
  · obtain ⟨e,b,w⟩ := exists_edge
    obtain ⟨l,s⟩ := edge_line e
    refine ⟨r,l,pos,?_⟩
    intro y hy hf
    obtain ⟨f,z,p⟩ := m _ hf
    have eq : e = f := Classical.byContradiction fun ne =>
      out (n e b f z ne x ⟨w,hit _ hy f z p⟩)
    subst f; exact s p
  refine ⟨r,⟨1,0,0,.inl one_ne_zero⟩,pos,?_⟩
  intro y hy hf
  obtain ⟨f,z,p⟩ := m _ hf
  exact (exists_edge ⟨f,z,hit _ hy f z p⟩).elim

private theorem toward (cl : IsClosed R) (l : Line) (cv : Convex ℝ U)
    (avoid : ∀ z ∈ U, z ∈ frontier R → l.val z = 0)
    {p q : Plane} (a : p ∈ U) (b : q ∈ U) (m : p ∈ R)
    (n : l.val p ≠ 0) (side : 0 ≤ l.val p * l.val q) : q ∈ R := by
  have sub : openSegment ℝ p q ⊆ R := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := EligibleGraph.mem_open_iff.mp hz
    have st := cv.segment_subset a b
    have inU := st (EligibleGraph.mem_segment_iff.mpr ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩)
    have pos : 0 < l.val p * l.val (interpolate p q t) := by
      rw [l.interp]
      nlinarith only [mul_pos (sub_pos.mpr ht.2) (sq_pos_of_ne_zero n),
        mul_nonneg ht.1.le side]
    have seg : segment ℝ p (interpolate p q t) ⊆ R := by
      refine away cl (convex_segment _ _).isPreconnected ?_ ⟨p,left_mem_segment _ _ _,m⟩
      intro y hy e
      have zero := avoid y (cv.segment_subset a inU hy) e
      obtain ⟨s,hs,rfl⟩ := EligibleGraph.mem_segment_iff.mp hy
      rw [l.interp] at zero
      have gt : 0 < (1-s)*(l.val p)^2 + s*(l.val p*l.val (interpolate p q t)) := by
        rcases eq_or_lt_of_le hs.1 with g|g
        · rw [← g]; simpa using sq_pos_of_ne_zero n
        exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg _))
          (mul_pos g pos)
      exact gt.ne' (by linear_combination l.val p * zero)
    exact seg (right_mem_segment _ _ _)
  have h := closure_minimal sub cl
  rw [closure_openSegment] at h
  exact h (right_mem_segment _ _ _)

theorem Polygon.corners (h : Polygon R C) : Corners R C := by
  intro x hx out
  obtain ⟨r,l,pos,avoid⟩ := h.local_line out
  let U := Metric.ball x r
  have cv : Convex ℝ U := Dual.convex_box x r
  have cl := h.region.compact.isClosed
  obtain ⟨u,hu,mu⟩ := (closure_inter_open_nonempty_iff Metric.isOpen_ball).mp
    (show (closure (interior R) ∩ U).Nonempty from ⟨x,h.region.full hx,Metric.mem_ball_self pos⟩)
  obtain ⟨w,⟨hw,mw⟩,nz⟩ := dense_iff_inter_open.mp l.dense _
    (isOpen_interior.inter Metric.isOpen_ball) ⟨u,hu,mu⟩
  refine ⟨r,pos,convex_iff_segment_subset.mpr ?_⟩
  intro a ha b hb z hz
  have mz := cv.segment_subset ha.2 hb.2 hz
  refine ⟨?_,mz⟩
  by_cases e : l.val z = 0
  · exact toward cl l cv avoid mw mz (interior_subset hw) nz (by rw [e,mul_zero])
  obtain ⟨t,ht,eq⟩ := EligibleGraph.mem_segment_iff.mp hz
  have sum : 0 < (1-t)*(l.val a*l.val z) + t*(l.val b*l.val z) := by
    have f := l.interp a b t
    rw [eq] at f
    nlinarith only [sq_pos_of_ne_zero e,congrArg (· * l.val z) f]
  by_cases p : 0 < l.val a * l.val z
  · exact toward cl l cv avoid ha.2 mz ha.1 (left_ne_zero_of_mul p.ne') p.le
  have q : 0 < l.val b * l.val z := by
    by_contra! bad
    exact not_le.mpr sum (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2)
      (le_of_not_gt p)) (mul_nonpos_of_nonneg_of_nonpos ht.1 bad))
  exact toward cl l cv avoid hb.2 mz hb.1 (left_ne_zero_of_mul q.ne') q.le
end UltrametricPotentials.Wolenski
