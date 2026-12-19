import ArmRestriction
/-! A compatible family of short charts gives an actual map on the
metric quotient. The quotient itself supplies a simultaneous witness for
all lower bounds, including on repeated labels. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Reduce
open Intrinsic Perturb Vary
open scoped Classical
variable {α : Type} {Y : Type*} [MetricSpace Y] {p : α → Plane} {a b c d : α}
  {k t : ℝ} {f g : Plane → Y}

open Collapse Present Finset
variable {n i j l r m : ℕ} {K H : Faces} {I J : Finset ℕ} {x y : Node}
  {A B : Arm α} {ι : ℕ → α} {q : Config} {Q : Rule α Y} {F G : Node → Y}

variable {T : Pattern n} {s : ℝ} {v : α → Y}

theorem Local.walk (h : Local q n k K F)
    (u : Vary.Path (cells K) (position q n) x y s) : dist (F x) (F y) ≤ k*s := by
  induction u with
  | start => simp
  | @step a b _ W _ m hx hy ih =>
    obtain ⟨I,i,rfl⟩ := mem_image.mp m
    rw [mul_add]
    exact (dist_triangle _ (F a) _).trans (add_le_add ih (h I i a hx b hy))

theorem Local.global_bound (h : Local q n k K F) (hk : 0 ≤ k) (H : Collapse.Boundary K n)
    (x y : Point K) : dist (F x.val) (F y.val) ≤ k * diskDist K n q x y := by
  have joined := H.join x.property y.property
  rcases hk.eq_or_lt with e|pos
  · obtain ⟨s,u⟩ := joined (position q n)
    simpa [← e] using h.walk u
  apply (div_le_iff₀' pos).mp
  apply le_csInf (show {s | Vary.Path (cells K) (position q n) x.val y.val s}.Nonempty from
    joined _)
  intro s u
  exact (div_le_iff₀' pos).mpr (h.walk u)

theorem Local.descend (h : Local q n k K F) (hk : 0 ≤ k) (H : Collapse.Boundary K n) :
    ∃ G : H.Space q → Y, (∀ x y, dist (G x) (G y) ≤ k * dist x y) ∧
      ∀ x : Point K, G (H.project q x) = F x.val := by
  have eq (x y : Point K) (e : diskDist K n q x y = 0) : F x.val = F y.val := by
    have u := h.global_bound hk H x y
    rw [e,mul_zero] at u
    exact dist_eq_zero.mp (le_antisymm u dist_nonneg)
  refine ⟨Quotient.lift (fun x : Point K => F x.val) eq,?_,fun _ => rfl⟩
  intro x y
  exact Quotient.inductionOn₂ x y (fun a b => h.global_bound hk H a b)

def projection (H : Collapse.Boundary K n) (q : Config) (x : Node) : H.Space q :=
  if h : x ∈ domain K then H.project q ⟨x,h⟩
  else H.project q (H.vertex (Nat.zero_le n))

theorem projected (H : Collapse.Boundary K n) (q : Config) (h : x ∈ domain K) :
    projection H q x = H.project q ⟨x,h⟩ := dif_pos h

theorem project_local (H : Collapse.Boundary K n) (q : Config) : Local q n 1 K (projection H q) := by
  intro I m x hx y hy
  rw [projected H q ⟨I,m,hx⟩,projected H q ⟨I,m,hy⟩,one_mul]
  exact (H.face_distance q m _ _ hx hy).le

theorem projected_corner (H : Collapse.Boundary K n) (q : Config) (hi : i ≤ n) (hj : j ≤ n) :
    dist (projection H q (corner i)) (projection H q (corner j)) = cornerDist K n q i j := by
  rw [projected H q (H.corner_in hi),projected H q (H.corner_in hj)]
  rfl

omit [MetricSpace Y] in
theorem end_trace (anc : Anchors p v Q) (hi : i ≤ n) (hj : j ≤ n)
    (h : Trace ι (p ∘ ι) n Q F i j) :
    F (corner i) = v (ι i) ∧ F (corner j) = v (ι j) := by
  obtain ⟨g,m,z⟩ := h
  rw [z (corner i) (corner_mem.mpr (by simp)),z (corner j) (corner_mem.mpr (by simp)),
    position_corner _ hi,position_corner _ hj]
  exact anc _ _ _ m

theorem ChartMap.mark (h : ChartMap ι (p ∘ ι) n k Q K F) (anc : Anchors p v Q) (hi : i ≤ n) :
    F (corner i) = v (ι i) := by
  rcases hi.eq_or_lt with e|lt
  · subst i; exact (end_trace anc le_rfl (Nat.zero_le _) h.2.2).1
  exact (end_trace anc hi lt (h.2.1 i lt)).1

theorem trace_ends (h : Local (p ∘ ι) n k K F) (m : I ∈ K) (a : i ∈ I) (b : j ∈ I)
    (ne : i ≠ j) (hi : i ≤ n) (hj : j ≤ n)
    (x : F (corner i) = v (ι i)) (y : F (corner j) = v (ι j)) :
    Trace ι (p ∘ ι) n (Ends p v) F i j := by
  have sub : ({i,j} : Finset ℕ) ⊆ I := by
    intro u hu; rcases mem_insert.mp hu with rfl|e
    · exact a
    rwa [mem_singleton.mp e]
  obtain ⟨g,_,w⟩ := factor_chart (F:=F) (k:=k) (edge_image hi hj ne (p ∘ ι))
    (fun _ hx _ hy => h _ m _ (enlarge hx sub) _ (enlarge hy sub))
  rw [w (corner i) (corner_mem.mpr (by simp)),position_corner _ hi] at x
  rw [w (corner j) (corner_mem.mpr (by simp)),position_corner _ hj] at y
  exact ⟨g,⟨x,y⟩,w⟩

theorem endpoint_iff (code : Code ι 0 n T.faces A) :
    Solves p k (Ends p v) (outer ι n A) ↔
    ∃ F, Local (p ∘ ι) n k T.faces F ∧ ∀ i ≤ n, F (corner i) = v (ι i) := by
  rw [outer_iff code]
  constructor
  · rintro ⟨F,h⟩
    exact ⟨F,h.1,fun _ hi => h.mark (ends_anchor p v) hi⟩
  rintro ⟨F,h,e⟩
  refine ⟨F,h,?_,?_⟩
  · intro i hi
    obtain ⟨I,m,l,r⟩ := T.boundary.successive _ hi
    exact trace_ends h m l r (by omega) (by omega) hi (e _ (by omega)) (e _ hi)
  obtain ⟨I,m,l,r⟩ := T.split.base T.size
  exact trace_ends h m r l T.boundary.size.ne' le_rfl (Nat.zero_le _) (e _ le_rfl) (e _ (Nat.zero_le _))


end UltrametricPotentials.Moments.Reduce
