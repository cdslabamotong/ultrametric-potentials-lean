import WTopology
/-! Splitting a finite arrangement into two connected subregions
along a convex seam. Neither a triangulation nor a dual tree is assumed. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Wolenski
open Set
open scoped Classical
variable {R A B : Region}

structure Line where
  a : ℝ
  b : ℝ
  c : ℝ
  proper : a ≠ 0 ∨ b ≠ 0

def Line.val (l : Line) (x : Plane) := l.a*x.1 + l.b*x.2 + l.c
def Line.read (l : Line) (x : Plane) := -l.b*x.1 + l.a*x.2
def Line.wall (l : Line) := {x | l.val x = 0}
def Line.side (l : Line) (S : Region) :=
  (∀ x ∈ S, l.val x ≤ 0) ∨ (∀ x ∈ S, 0 ≤ l.val x)

theorem Line.cont (l : Line) : Continuous l.val := by unfold val; fun_prop
theorem Line.interp (l : Line) (x y : Plane) (t : ℝ) :
    l.val (interpolate x y t) = (1-t)*l.val x + t*l.val y := by
  simp only [val,interpolate]; ring

theorem Line.unique (l : Line) {x y : Plane} (hx : x ∈ l.wall) (hy : y ∈ l.wall)
    (e : l.read x = l.read y) : x = y := by
  have pos : 0 < l.a^2 + l.b^2 := by
    rcases l.proper with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  change l.val x = 0 at hx
  change l.val y = 0 at hy
  unfold val at hx hy; unfold read at e
  apply Prod.ext <;> apply mul_left_cancel₀ pos.ne'
  · linear_combination l.a * hx - l.a * hy - l.b * e
  · linear_combination l.b * hx - l.b * hy + l.a * e

theorem Line.seam (l : Line) (k : Contracts (A ∪ B)) (a : IsCompact A) (b : IsCompact B)
    (u : IsPreconnected A) (v : IsPreconnected B) (sub : A ∩ B ⊆ l.wall) :
    Convex ℝ (A ∩ B) := by
  rw [convex_iff_segment_subset]
  intro x hx y hy z hz
  obtain ⟨t,ht,rfl⟩ := EligibleGraph.mem_segment_iff.mp hz
  let w := interpolate x y t
  have eq : w ∈ l.wall := by
    change l.val (interpolate x y t) = 0
    rw [l.interp,show l.val x = 0 from sub hx,show l.val y = 0 from sub hy]; ring
  have read : l.read w = (1-t)*l.read x + t*l.read y := by
    simp only [Line.read,w,interpolate]; ring
  have aux (p q : Plane) (hp : p ∈ A ∩ B) (hq : q ∈ A ∩ B)
      (lo : l.read p ≤ l.read w) (hi : l.read w ≤ l.read q) : w ∈ A ∩ B := by
    rcases lo.eq_or_lt with e|lt
    · exact (l.unique (sub hp) eq e) ▸ hp
    rcases hi.eq_or_lt with e|gt
    · exact (l.unique (sub hq) eq e.symm) ▸ hq
    obtain ⟨s,hs,es⟩ := no_gap k a b u v
      (φ := fun p => l.read p - l.read w) (by unfold Line.read; fun_prop)
      hp hq (sub_neg.mpr lt) (sub_pos.mpr gt)
    exact (l.unique (sub hs) eq (sub_eq_zero.mp es)) ▸ hs
  rcases le_total (l.read x) (l.read y) with h|h
  · exact aux x y hx hy (by nlinarith [ht.1]) (by nlinarith [ht.2])
  exact aux y x hy hx (by nlinarith [ht.2]) (by nlinarith [ht.1])

abbrev Family := Finset Region
def Covers (R : Region) (P : Region → Prop) (L : Region) (S : Family) : Prop :=
  (∀ U ∈ S, P U ∧ U ⊆ R) ∧ (∀ x ∈ R, ∃ U ∈ S, x ∈ U) ∧
    ∀ U ∈ S, ∀ V ∈ S, U ≠ V → U ∩ V ⊆ L

theorem coarsen {P : Region → Prop} {L : Region} {S : Family} (start : Covers R P L S) :
    ∃ T : Family, Covers R P L T ∧ ∀ U ∈ T, ∀ V ∈ T, U ≠ V → ¬P (U ∪ V) := by
  let good := fun n => ∃ T : Family, Covers R P L T ∧ T.card = n
  have en : ∃ n, good n := ⟨_,S,start,rfl⟩
  obtain ⟨T,h,eq⟩ := Nat.find_spec en
  refine ⟨T,h,?_⟩
  intro U hu V hv ne ok
  let Z := (T.erase U).erase V
  have hz (W) : W ∈ Z ↔ W ≠ V ∧ W ≠ U ∧ W ∈ T := by simp only [Z,Finset.mem_erase]
  let D := insert (U ∪ V) Z
  have sub : U ∪ V ⊆ R := union_subset (h.1 _ hu).2 (h.1 _ hv).2
  have bound (W) (m : W ∈ Z) : (U ∪ V) ∩ W ⊆ L := by
    obtain ⟨v,u,w⟩ := (hz W).mp m
    rw [union_inter_distrib_right]
    exact union_subset (h.2.2 _ hu _ w u.symm) (h.2.2 _ hv _ w v.symm)
  have cover : Covers R P L D := by
    refine ⟨?_,?_,?_⟩
    · intro W hw
      rcases Finset.mem_insert.mp hw with rfl|m
      · exact ⟨ok,sub⟩
      exact h.1 _ ((hz _).mp m).2.2
    · intro x hx
      obtain ⟨W,m,l⟩ := h.2.1 x hx
      by_cases u : W = U
      · subst W; exact ⟨_,Finset.mem_insert_self _ _,Or.inl l⟩
      by_cases v : W = V
      · subst W; exact ⟨_,Finset.mem_insert_self _ _,Or.inr l⟩
      exact ⟨_,Finset.mem_insert_of_mem ((hz _).mpr ⟨v,u,m⟩),l⟩
    intro W hw X hx n
    rcases Finset.mem_insert.mp hw with rfl|w <;> rcases Finset.mem_insert.mp hx with rfl|x
    · exact (n rfl).elim
    · exact bound _ x
    · rw [inter_comm]; exact bound _ w
    exact h.2.2 _ ((hz _).mp w).2.2 _ ((hz _).mp x).2.2 n
  have low := Nat.find_min' en (show good D.card from ⟨_,cover,rfl⟩)
  have high : D.card ≤ Z.card + 1 := Finset.card_insert_le _ _
  have two := Finset.one_lt_card.mpr ⟨U,hu,V,hv,ne⟩
  unfold Z at high
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne.symm,hv⟩),
    Finset.card_erase_of_mem hu] at high
  omega

def Block (F : Family) (U : Region) : Prop :=
  IsCompact U ∧ IsConnected U ∧ ∀ x ∈ U, ∃ W ∈ F, x ∈ W ∧ W ⊆ U

variable {F : Family}

theorem Block.merge (u : Block F A) (v : Block F B) (n : (A ∩ B).Nonempty) :
    Block F (A ∪ B) := by
  refine ⟨u.1.union v.1,u.2.1.union n v.2.1,?_⟩
  intro x m
  rcases m with l|l
  · obtain ⟨W,h,p,s⟩ := u.2.2 _ l
    exact ⟨W,h,p,s.trans subset_union_left⟩
  obtain ⟨W,h,p,s⟩ := v.2.2 _ l
  exact ⟨W,h,p,s.trans subset_union_right⟩

theorem touching {S : Family} {L : Region} {P : Region → Prop}
    (conn : IsConnected R) (cov : Covers R P L S)
    (q : ∀ U, P U → IsCompact U ∧ U.Nonempty ∧ U ≠ R) :
    ∃ U ∈ S, ∃ V ∈ S, U ≠ V ∧ (U ∩ V).Nonempty := by
  obtain ⟨p,hp⟩ := conn.1
  obtain ⟨U,m,l⟩ := cov.2.1 p hp
  obtain ⟨c,_,n⟩ := q U (cov.1 U m).1
  have sub := (cov.1 U m).2
  obtain ⟨x,hx,notu⟩ := not_subset.mp (fun bad => n (Subset.antisymm sub bad))
  let Z := (↑(S.erase U) : Set Region)
  have cv : IsCompact (⋃₀ Z) := (S.erase U).finite_toSet.isCompact_sUnion
    fun V h => (q V (cov.1 V (Finset.mem_erase.mp h).2).1).1
  have all : R ⊆ U ∪ ⋃₀ Z := by
    intro y hy
    obtain ⟨V,v,b⟩ := cov.2.1 y hy
    by_cases e : V = U
    · subst V; exact .inl b
    exact .inr ⟨_,Finset.mem_erase.mpr ⟨e,v⟩,b⟩
  obtain ⟨w,_,a,V,v,b⟩ := isPreconnected_closed_iff.mp conn.2 U (⋃₀ Z)
    c.isClosed cv.isClosed all ⟨p,hp,l⟩ ⟨x,hx,(all hx).resolve_left notu⟩
  exact ⟨_,m,_,(Finset.mem_erase.mp v).2,(Finset.mem_erase.mp v).1.symm,w,a,b⟩

theorem split (u : Block F R) (data : ∀ W ∈ F, IsCompact W ∧ IsConnected W)
    (l : Line) (side : ∀ W ∈ F, l.side W) (both : ¬l.side R) :
    ∃ A B, Block F A ∧ Block F B ∧ A ≠ R ∧ B ≠ R ∧ A ∪ B = R ∧
      (A ∩ B).Nonempty ∧ A ∩ B ⊆ l.wall := by
  let P := fun U => Block F U ∧ l.side U
  let S := F.filter fun W => W ⊆ R
  have init : Covers R P univ S := by
    refine ⟨?_,?_,fun _ _ _ _ _ => subset_univ _⟩
    · intro W hw
      obtain ⟨w,s⟩ := Finset.mem_filter.mp hw
      exact ⟨⟨⟨(data _ w).1,(data _ w).2,fun _ h => ⟨W,w,h,Subset.refl _⟩⟩,side W w⟩,s⟩
    intro x hx
    obtain ⟨W,w,m,s⟩ := u.2.2 x hx
    exact ⟨W,Finset.mem_filter.mpr ⟨w,s⟩,m⟩
  obtain ⟨T,h,minimal⟩ := coarsen init
  let Q := fun U => Block F U ∧ U ≠ R
  have mid : Covers R Q l.wall T := by
    refine ⟨?_,h.2.1,?_⟩
    · intro W m
      obtain ⟨⟨b,e⟩,s⟩ := h.1 W m
      exact ⟨⟨b,fun eq => both (eq ▸ e)⟩,s⟩
    intro W m V n ne x hx
    obtain ⟨w,g⟩ := (h.1 W m).1
    obtain ⟨v,f⟩ := (h.1 V n).1
    have no : ¬l.side (W ∪ V) := fun yes =>
      minimal W m V n ne ⟨w.merge v ⟨x,hx⟩,yes⟩
    rcases g with g|g <;> rcases f with f|f
    · exact (no (.inl fun z hz => hz.elim (g z) (f z))).elim
    · exact le_antisymm (g _ hx.1) (f _ hx.2)
    · exact le_antisymm (f _ hx.2) (g _ hx.1)
    exact (no (.inr fun z hz => hz.elim (g z) (f z))).elim
  obtain ⟨D,g,last⟩ := coarsen mid
  obtain ⟨A,a,B,b,n,hb⟩ := touching u.2.1 g fun _ h => ⟨h.1.1,h.1.2.1.1,h.2⟩
  obtain ⟨x,nx⟩ := (g.1 _ a).1
  obtain ⟨y,ny⟩ := (g.1 _ b).1
  exact ⟨A,B,x,y,nx,ny,Classical.byContradiction fun ne => last A a B b n ⟨x.merge y hb,ne⟩,
    hb,g.2.2 A a B b n⟩

structure Grid (F : Family) : Prop where
  good : ∀ U ∈ F, IsCompact U ∧ U.Nonempty ∧ Convex ℝ U
  cuts : ∀ U ∈ F, ∀ V ∈ F, U ≠ V →
    ∃ l : Line, (∀ W ∈ F, l.side W) ∧ ¬l.side (U ∪ V)

theorem grid_built (g : Grid F) (u : Block F R) (k : Contracts R) : Built R := by
  let cells := fun S : Region => F.filter fun W => W ⊆ S
  suffices ∀ D : Family, ∀ S : Region, cells S = D → Block F S → Contracts S → Built S from
    this (cells R) R rfl u k
  intro D
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    intro S eq h c
    have reduce (U) (p : Block F U) (s : U ⊆ S) (n : U ≠ S) (d : Contracts U) : Built U := by
      apply ih (cells U) _ U rfl p d
      rw [← eq]
      constructor
      · intro W hw
        obtain ⟨w,i⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨w,i.trans s⟩
      intro bad
      apply n
      apply Subset.antisymm s
      intro x hx
      obtain ⟨W,w,m,b⟩ := h.2.2 x hx
      exact (Finset.mem_filter.mp (bad (Finset.mem_filter.mpr ⟨w,b⟩))).2 m
    by_cases cv : Convex ℝ S
    · exact .base S h.1 h.2.1.1 cv
    rw [convex_iff_segment_subset] at cv
    push_neg at cv
    obtain ⟨x,hx,y,hy,no⟩ := cv
    obtain ⟨U,m,xu,su⟩ := h.2.2 x hx
    obtain ⟨V,n,yv,sv⟩ := h.2.2 y hy
    have ne : U ≠ V := by
      rintro rfl
      exact no (((g.good _ m).2.2.segment_subset xu yv).trans su)
    obtain ⟨l,side,forbid⟩ := g.cuts _ m _ n ne
    have both : ¬l.side S := fun s => forbid (s.imp
      (fun le z hz => le z (union_subset su sv hz)) (fun le z hz => le z (union_subset su sv hz)))
    obtain ⟨A,B,a,b,na,nb,ab,meet,wall⟩ := split h
      (fun W w => ⟨(g.good W w).1,(g.good W w).2.1,(g.good W w).2.2.isPreconnected⟩)
      l side both
    have ca : Contracts (A ∪ B) := ab.symm ▸ c
    have flat := l.seam ca a.1 b.1 a.2.1.2 b.2.1.2 wall
    have left := reduce A a (ab ▸ subset_union_left) na (ca.left a.1 b.1 meet flat)
    have cb : Contracts (B ∪ A) := by rwa [union_comm]
    have right := reduce B b (ab ▸ subset_union_right) nb (cb.left b.1 a.1
      (by rwa [inter_comm]) (by rwa [inter_comm]))
    exact ab ▸ Built.join left right meet flat
end UltrametricPotentials.Wolenski
