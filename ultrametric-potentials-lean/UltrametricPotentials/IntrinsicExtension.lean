import IntrinsicOnePoint
import Mathlib.Order.Zorn

/-!
# Intrinsic extension from finitely many marked corners

The finite intersection property in the compact target turns the finite
one-point theorem into a one-point theorem for any partial graph containing
the marked points. A maximal graph is consequently total.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Intrinsic
open Set

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {A C : Finset X} {v : X → Plane}

def ShortGraph (P : Set (X × Y)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, dist p.2 q.2 ≤ dist p.1 q.1

theorem ShortGraph.single {P : Set (X × Y)} (h : ShortGraph P)
    {x : X} {a b : Y} (ha : (x,a) ∈ P) (hb : (x,b) ∈ P) : a = b := by
  have le : dist a b ≤ dist x x := h _ ha _ hb
  rw [dist_self] at le
  exact dist_eq_zero.mp (le_antisymm le dist_nonneg)

theorem maximal_graph {P : Set (X × Y)} (h : ShortGraph P) :
    ∃ Q, P ⊆ Q ∧ Maximal ShortGraph Q := by
  apply zorn_subset_nonempty {Q | ShortGraph Q} _ P h
  intro chain sub hc _
  refine ⟨⋃₀ chain,?_,fun _ ha => subset_sUnion_of_mem ha⟩
  intro p hp q hq
  obtain ⟨U,hu,pu⟩ := mem_sUnion.mp hp
  obtain ⟨V,hv,qv⟩ := mem_sUnion.mp hq
  rcases hc.total hu hv with e | e
  · exact (show ShortGraph V from sub hv) p (e pu) q qv
  · exact (show ShortGraph U from sub hu) p pu q (e qv)

theorem ShortGraph.add {P : Set (X × Y)} (h : ShortGraph P) {x : X} {y : Y}
    (valid : ∀ p ∈ P, dist y p.2 ≤ dist x p.1) : ShortGraph (insert (x,y) P) := by
  intro p hp q hq
  rcases mem_insert_iff.mp hp with rfl | hp <;> rcases mem_insert_iff.mp hq with rfl | hq
  · simp
  · exact valid _ hq
  · rw [dist_comm,dist_comm p.1]
    exact valid _ hp
  · exact h p hp q hq

variable [CompactSpace Y] [Nonempty Y]

theorem maximal_total (F : CAT X) (G : CAT Y) (d : Development v C)
    {P : Set (X × Y)} (maximal : Maximal ShortGraph P)
    (marked : ∀ i ∈ C, ∃ y, (i,y) ∈ P) (x : X) : ∃ y, (x,y) ∈ P := by
  classical
  by_contra missing
  let f (i : X) := if h : ∃ y, (i,y) ∈ P then h.choose else Classical.arbitrary Y
  have graph (i : X) (hi : ∃ y, (i,y) ∈ P) : (i,f i) ∈ P := by
    unfold f
    rw [dif_pos hi]
    exact hi.choose_spec
  let balls (p : P) := Metric.closedBall p.val.2 (dist x p.val.1)
  have fip (B : Finset P) : ((univ : Set Y) ∩ ⋂ p ∈ B, balls p).Nonempty := by
    let S := C ∪ B.image (fun p : P => p.val.1)
    have defined (i : X) (hi : i ∈ S) : ∃ y, (i,y) ∈ P := by
      rcases Finset.mem_union.mp hi with e | e
      · exact marked i e
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp e
      exact ⟨p.val.2,p.property⟩
    have lip : ShortOn (↑S) f := fun i hi j hj =>
      maximal.1 _ (graph i (defined i hi)) _ (graph j (defined j hj))
    have hx : x ∉ S := fun h => missing (defined x h)
    obtain ⟨y,hy⟩ := one_point F G d (A:=S) Finset.subset_union_left hx lip
    refine ⟨y,mem_univ _,mem_iInter₂.mpr ?_⟩
    intro p hp
    have h : p.val.1 ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
    have eq : f p.val.1 = p.val.2 := maximal.1.single (graph _ (defined _ h)) p.property
    exact Metric.mem_closedBall.mpr (eq ▸ hy _ h)
  obtain ⟨y,_,hy⟩ := isCompact_univ.inter_iInter_nonempty balls
    (fun _ => Metric.isClosed_closedBall) fip
  have valid (p : X × Y) (hp : p ∈ P) : dist y p.2 ≤ dist x p.1 :=
    Metric.mem_closedBall.mp (mem_iInter.mp hy ⟨p,hp⟩)
  have sub := maximal.2 (maximal.1.add valid) (subset_insert (x,y) P)
  exact missing ⟨y,sub (mem_insert _ _)⟩

/-- The metric form of Lemma 4.1. The domain may be any subset containing
the marked corners. No finiteness assumption on the prescribed subset is needed. -/
theorem extend_set (F : CAT X) (G : CAT Y) (d : Development v C)
    (S : Set X) (sub : (↑C : Set X) ⊆ S)
    (g : S → Y) (lip : ∀ i j : S, dist (g i) (g j) ≤ dist i.val j.val) :
    ∃ f : X → Y, (∀ i : S, f i.val = g i) ∧ ∀ a b, dist (f a) (f b) ≤ dist a b := by
  let P := Set.range (fun i : S => (i.val,g i))
  have h : ShortGraph P := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact lip i j
  obtain ⟨Q,emb,m⟩ := maximal_graph h
  have marked : ∀ i ∈ C, ∃ y, (i,y) ∈ Q := fun i hi =>
    ⟨g ⟨i,sub hi⟩,emb ⟨⟨i,sub hi⟩,rfl⟩⟩
  let f (i : X) := (maximal_total F G d m marked i).choose
  have hf (i : X) : (i,f i) ∈ Q := (maximal_total F G d m marked i).choose_spec
  exact ⟨f, fun i => m.1.single (hf _) (emb ⟨i,rfl⟩), fun a b => m.1 _ (hf a) _ (hf b)⟩

/-- The original finite-domain quantifiers with the metric source facts
listed in Section 3 of Draft 2. -/
theorem intrinsic_extension (F : CAT X) (G : CAT Y) (d : Development v C)
    (sub : C ⊆ A) (g : A → Y) (lip : ∀ i j : A, dist (g i) (g j) ≤ dist i.val j.val) :
    ∃ f : X → Y, (∀ i : A, f i.val = g i) ∧ ∀ a b, dist (f a) (f b) ≤ dist a b :=
  extend_set F G d (↑A) (fun _ hi => sub hi) g lip

end UltrametricPotentials.Intrinsic
