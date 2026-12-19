import WPaths
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Wolenski
open Set Intrinsic Moments Moments.Perturb
open scoped Classical
variable {U V R : Region} {x y z : Plane} {s t a b L K : ℝ}

/-- A retraction used both for contracting a child region and for
removing excursions from a rectifiable curve. -/
theorem retract (cu : IsCompact U) (cv : IsCompact V) (ne : (U ∩ V).Nonempty)
    (flat : Convex ℝ (U ∩ V)) :
    ∃ r : Plane → Plane, ContinuousOn r (U ∪ V) ∧ MapsTo r (U ∪ V) U ∧
    (∀ x ∈ U, r x = x) ∧ ∀ x ∈ V, ∀ y ∈ V, length (r x) (r y) ≤ length x y := by
  choose p hp using Hull.nearest_exists (cu.inter cv) ne
  have proj : Hull.Projects (U ∩ V) p := hp
  let r := fun x => if x ∈ U then x else p x
  have fixed (x) (m : x ∈ U) : r x = x := if_pos m
  have eq (x) (m : x ∈ V) : r x = p x := by
    by_cases n : x ∈ U
    · exact (fixed x n).trans ((hp x).fixes ⟨n,m⟩).symm
    exact if_neg n
  refine ⟨r,ContinuousOn.union_isClosed cu.isClosed cv.isClosed
    (continuousOn_id.congr fixed) ((proj.continuous flat).continuousOn.congr eq),?_,fixed,?_⟩
  · intro x hx
    rcases hx with h|h
    · rwa [fixed _ h]
    rw [eq _ h]; exact (hp x).mem.1
  intro x hx y hy
  rw [eq _ hx,eq _ hy]
  exact Real.sqrt_le_sqrt ((hp x).short (hp y) flat)

theorem cross_time {f : ℝ → Plane} (cu : IsCompact U) (cv : IsCompact V)
    (st : s ≤ t) (cf : ContinuousOn f (Icc s t)) (m : MapsTo f (Icc s t) (U ∪ V))
    (l : f s ∈ U) (r : f t ∈ V) :
    ∃ w ∈ Icc s t, f w ∈ U ∩ V := by
  obtain ⟨_,⟨w,hw,rfl⟩,h⟩ := isPreconnected_closed_iff.mp
    (isPreconnected_Icc.image f cf) U V cu.isClosed cv.isClosed m.image_subset
      ⟨_,⟨s,⟨le_rfl,st⟩,rfl⟩,l⟩ ⟨_,⟨t,⟨st,le_rfl⟩,rfl⟩,r⟩
  exact ⟨w,hw,h⟩

theorem Cost.split (cu : IsCompact U) (cv : IsCompact V) (hx : x ∈ U) (hy : y ∈ V)
    (p : Cost (U ∪ V) x y L) :
    ∃ z ∈ U ∩ V, d (U ∪ V) x z + d (U ∪ V) z y ≤ L := by
  obtain ⟨a,b,f,c,ab,hf,m,rfl,rfl,k,h⟩ := p
  obtain ⟨w,hw,mem⟩ := cross_time cu cv ab hf m hx hy
  have l : Icc a w ⊆ Icc a b := Icc_subset_Icc le_rfl hw.2
  have r : Icc w b ⊆ Icc a b := Icc_subset_Icc hw.1 le_rfl
  have u : Cost (U ∪ V) (f a) (f w) (c w - c a) :=
    ⟨a,w,f,c,hw.1,hf.mono l,m.mono_left l,rfl,rfl,le_rfl,
      fun s t i j v => h s t i j (v.trans hw.2)⟩
  have v : Cost (U ∪ V) (f w) (f b) (c b - c w) :=
    ⟨w,b,f,c,hw.2,hf.mono r,m.mono_left r,rfl,rfl,le_rfl,
      fun s t i j => h s t (hw.1.trans i) j⟩
  exact ⟨_,mem,by linarith only [u.bound,v.bound,k]⟩

theorem Cost.trim (cu : IsCompact U) (cv : IsCompact V) (ne : (U ∩ V).Nonempty)
    (flat : Convex ℝ (U ∩ V)) (hx : x ∈ U) (hy : y ∈ U) (p : Cost (U ∪ V) x y L) :
    Cost U x y L := by
  obtain ⟨r,cr,mr,fix,lip⟩ := retract cu cv ne flat
  obtain ⟨a,b,f,c,ab,hf,m,rfl,rfl,k,h⟩ := p
  refine ⟨a,b,r ∘ f,c,ab,cr.comp hf m,mr.comp m,fix _ hx,fix _ hy,k,?_⟩
  intro s t i j v
  simp only [Function.comp_apply]
  have sub := Icc_subset_Icc i v
  have ls := m (show s ∈ Icc a b from ⟨i,j.trans v⟩)
  have rt := m (show t ∈ Icc a b from ⟨i.trans j,v⟩)
  rcases ls with l|l <;> rcases rt with u|u
  · rw [fix _ l,fix _ u]; exact h s t i j v
  · obtain ⟨w,⟨sw,wt⟩,p,q⟩ := cross_time cu cv j (hf.mono sub) (m.mono_left sub) l u
    have e := (lip _ q _ u).trans (h w t (i.trans sw) wt v)
    rw [fix _ p] at e
    rw [fix _ l]
    linarith only [triangle_length (f s) (f w) (r (f t)),e,h s w i sw (wt.trans v)]
  · obtain ⟨w,⟨sw,wt⟩,p,q⟩ := cross_time cv cu j (hf.mono sub)
      (by rw [union_comm]; exact m.mono_left sub) l u
    have e := (lip _ l _ p).trans (h s w i sw (wt.trans v))
    rw [fix _ q] at e
    rw [fix _ u]
    linarith only [triangle_length (r (f s)) (f w) (f t),e,h w t (i.trans sw) wt v]
  exact (lip _ l _ u).trans (h s t i j v)

theorem restrict_d (u : Built U) (v : Built V) (ne : (U ∩ V).Nonempty)
    (flat : Convex ℝ (U ∩ V)) (hx : x ∈ U) (hy : y ∈ U) :
    d (U ∪ V) x y = d U x y := by
  apply le_antisymm
  · exact le_csInf (u.finite hx hy) fun _ p => (Cost.mono p subset_union_left).bound
  exact le_csInf ((u.join v ne flat).finite (.inl hx) (.inl hy))
    fun _ p => (Cost.trim u.compact v.compact ne flat hx hy p).bound

structure Pt {R : Region} (_h : Built R) where
  loc : Plane
  mem : loc ∈ R

variable {h : Built R}

theorem separates (a b : Plane) : dist a b ≤ length a b :=
  (sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
    ((Hull.product_comparison a b).1.trans_eq (length_sq a b).symm)

instance : MetricSpace (Pt h) where
  dist a b := d R a.loc b.loc
  dist_self a := by
    have eq : length a.loc a.loc = 0 := by simp [length,distSq]
    have l := h.lower a.mem a.mem
    have r := (line_cost (x := a.loc) (y := a.loc) (R := R)
      (by simpa using a.mem)).bound
    exact le_antisymm (r.trans eq.le) (eq.ge.trans l)
  dist_comm a b := h.symm a.mem b.mem
  dist_triangle a b c := h.tri a.mem b.mem c.mem
  eq_of_dist_eq_zero := by
    rintro ⟨a,ha⟩ ⟨b,hb⟩ eq
    have w : a = b := dist_le_zero.mp ((separates a b).trans ((h.lower ha hb).trans eq.le))
    subst b; rfl

theorem loc_short (x y : Pt h) : dist x.loc y.loc ≤ dist x y :=
  (separates _ _).trans (h.lower x.mem y.mem)

theorem loc_cont : Continuous (Pt.loc ( _h := h)) := by
  rw [Metric.continuous_iff]
  exact fun _ ε e => ⟨ε,e,fun _ r => (loc_short _ _).trans_lt r⟩

theorem straight_of_segment {a b : Pt h} (sub : segment ℝ a.loc b.loc ⊆ R) :
    Straight Pt.loc a b := by
  have eq : dist a b = length a.loc b.loc :=
    le_antisymm (line_cost sub).bound (h.lower a.mem b.mem)
  rw [Straight,eq,length_sq]

theorem compact_part (h : Built R) (u : Built U) (sub : U ⊆ R) :
    IsCompact ((Pt.loc : Pt h → Plane) ⁻¹' U) := by
  induction u with
  | base U c ne cv =>
    let f : Plane → Pt h := fun p =>
      if m : p ∈ U then ⟨p,sub m⟩ else ⟨ne.choose,sub ne.choose_spec⟩
    have e (p) (m : p ∈ U) : (f p).loc = p := by simp [f,m]
    have eq : Pt.loc ⁻¹' U = f '' U := by
      ext p
      constructor
      · intro m; exact ⟨p.loc,m,by simp [f,show p.loc ∈ U from m]⟩
      rintro ⟨q,m,rfl⟩; exact show (f q).loc ∈ U by rwa [e q m]
    rw [eq]
    apply c.image_of_continuousOn
    rw [Metric.continuousOn_iff]
    intro x hx ε he
    refine ⟨ε/2,half_pos he,?_⟩
    intro y hy close
    have ss : segment ℝ (f y).loc (f x).loc ⊆ R := by
      rw [e x hx,e y hy]; exact (cv.segment_subset hy hx).trans sub
    have le : dist (f y) (f x) ≤ length (f y).loc (f x).loc := (line_cost ss).bound
    rw [e x hx,e y hy] at le
    apply le.trans_lt
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) he.le).mp
    change length y x ^ 2 < ε ^ 2
    rw [length_sq]
    have small := (sq_lt_sq₀ dist_nonneg (half_pos he).le).mpr close
    linarith only [(Hull.product_comparison y x).2,small,sq_nonneg ε]
  | join _ _ _ _ i j =>
    exact (i (subset_union_left.trans sub)).union (j (subset_union_right.trans sub))

instance : CompactSpace (Pt h) := by
  have e : (Pt.loc : Pt h → Plane) ⁻¹' R = univ := eq_univ_of_forall fun x => x.mem
  exact ⟨e ▸ compact_part h h (Subset.refl _)⟩

instance : Nonempty (Pt h) := ⟨⟨h.nonempty.choose,h.nonempty.choose_spec⟩⟩
end UltrametricPotentials.Wolenski
