import SideMultipliers
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Vary
open Intrinsic Perturb Filter Topology Finset
open scoped Classical
variable {X : Type*} [MetricSpace X] {n i j : ℕ}
  {D E U : X → Plane} {C : Finset X} {F : Finset (Set X)} {v : ℕ → X}
  {T : Triangulation (D ∘ v) n} {a b c : X} {s r : ℝ}

variable {x y z : X}
theorem on_geodesic (G : CAT X) (e : dist a b = dist a x + dist x b) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, G.seg a b t = x := by
  by_cases u : x = a
  · subst x; exact ⟨0,⟨le_rfl,zero_le_one⟩,G.start _ _⟩
  by_cases v : x = b
  · subst x; exact ⟨1,⟨zero_le_one,le_rfl⟩,G.stop _ _⟩
  obtain ⟨t,ht,h⟩ := Between.param (show Between a x b from ⟨u,v,e⟩) G
  exact ⟨t,⟨ht.1.le,ht.2.le⟩,h⟩

theorem line_metric (G : CAT X) (hx : dist a b = dist a x + dist x b)
    (hy : dist a b = dist a y + dist y b) : dist x y = |dist a x - dist a y| := by
  obtain ⟨t,ht,rfl⟩ := on_geodesic G hx
  obtain ⟨s,hs,rfl⟩ := on_geodesic G hy
  rw [G.speed _ _ _ _ ht hs,G.left _ _ ht,G.left _ _ hs,← sub_mul,abs_mul,abs_of_nonneg dist_nonneg]

def Chain (a b x y : X) := dist a b = dist a x + dist x y + dist y b

theorem Chain.parts (e : Chain a b x y) :
    dist a b = dist a x + dist x b ∧ dist a b = dist a y + dist y b ∧
    dist a y = dist a x + dist x y := by
  unfold Chain at e
  have left := dist_triangle a x b
  have right := dist_triangle x y b
  have l := dist_triangle a y b
  have r := dist_triangle a x y
  exact ⟨by linarith,by linarith,by linarith⟩

theorem Chain.partition (G : CAT X) (hz : z ∈ C) (cut : Between a z b)
    (clear : Clear C x y) (e : Chain a b x y) : Chain a z x y ∨ Chain z b x y := by
  obtain ⟨hx,hy,len⟩ := e.parts
  have h := line_metric G hx cut.2.2
  have k := line_metric G hy cut.2.2
  by_cases l : dist a y ≤ dist a z
  · rw [abs_of_nonpos (sub_nonpos.mpr l)] at k
    left; unfold Chain; linarith
  rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge l))] at k
  by_cases r : dist a z ≤ dist a x
  · rw [abs_of_nonneg (sub_nonneg.mpr r)] at h
    right; unfold Chain; rw [dist_comm z x]; linarith only [cut.2.2,hy,len,h]
  rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge r))] at h
  exact (clear z hz ⟨fun eq => r (by rw [eq]),fun eq => l (by rw [eq]),
    by rw [dist_comm z y]; linarith only [len,h,k]⟩).elim

theorem Chain.extend_left (cut : Between a z b) (e : Chain a z x y) : Chain a b x y := by
  unfold Chain at *
  linarith only [cut.2.2,e,dist_triangle y z b,dist_triangle a x b,dist_triangle x y b]

theorem Chain.extend_right (cut : Between a z b) (e : Chain z b x y) : Chain a b x y := by
  unfold Chain at *
  linarith only [cut.2.2,e,dist_triangle a z x,dist_triangle a x b,dist_triangle x y b]

theorem routed_iff (G : CAT X) (hz : z ∈ C) (cut : Between a z b) :
    RoutePiece C a b x y ↔ RoutePiece C a z x y ∨ RoutePiece C z b x y := by
  constructor
  · rintro ⟨h,k,e|e⟩
    · exact (Chain.partition G hz cut h e).imp (fun f => ⟨h,k,.inl f⟩) (fun f => ⟨h,k,.inl f⟩)
    · exact (Chain.partition G hz cut h.symm e).imp (fun f => ⟨h,k,.inr f⟩) (fun f => ⟨h,k,.inr f⟩)
  rintro (⟨h,k,e|e⟩|⟨h,k,e|e⟩)
  · exact ⟨h,k,.inl (Chain.extend_left cut e)⟩
  · exact ⟨h,k,.inr (Chain.extend_left cut e)⟩
  · exact ⟨h,k,.inl (Chain.extend_right cut e)⟩
  · exact ⟨h,k,.inr (Chain.extend_right cut e)⟩

theorem routed_points (h : RoutePiece C a b x y) :
    dist a b = dist a x + dist x b ∧ dist a b = dist a y + dist y b := by
  rcases h.2.2 with e|e
  · exact ⟨(Chain.parts e).1,(Chain.parts e).2.1⟩
  · exact ⟨(Chain.parts e).2.1,(Chain.parts e).1⟩

theorem routed_disjoint (cut : Between a z b)
    (l : RoutePiece C a z x y) (r : RoutePiece C z b x y) : False := by
  have uniq (p : X) (h : dist a z = dist a p + dist p z)
      (k : dist z b = dist z p + dist p b) : p = z := by
    rw [dist_comm z p] at k
    apply dist_eq_zero.mp
    linarith only [dist_triangle a p b,dist_nonneg (x:=p) (y:=z),cut.2.2,h,k]
  exact l.2.1 ((uniq x (routed_points l).1 (routed_points r).1).trans
    (uniq y (routed_points l).2 (routed_points r).2).symm)

def interior (C : Finset X) (a b : X) := C.filter (fun z => Between a z b)

theorem cut_smaller (hz : z ∈ C) (cut : Between a z b) :
    (interior C a z).card < (interior C a b).card := by
  apply card_lt_card
  constructor
  · intro y hy
    obtain ⟨m,e⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨m,e.1,?_,?_⟩
    · intro eq; subst y
      linarith only [cut.2.2,e.2.2,dist_pos.mpr cut.2.1,dist_nonneg (x:=b) (y:=z)]
    linarith only [dist_triangle a y b,dist_triangle y z b,cut.2.2,e.2.2]
  intro sub
  exact (mem_filter.mp (sub (mem_filter.mpr ⟨hz,cut⟩))).2.2.1 rfl

theorem interior_symm (C : Finset X) (a b : X) : interior C a b = interior C b a := by
  ext x
  simp only [interior,mem_filter,Between]
  rw [dist_comm a b,dist_comm a x,dist_comm x b,add_comm]
  tauto

end UltrametricPotentials.Moments.Vary
