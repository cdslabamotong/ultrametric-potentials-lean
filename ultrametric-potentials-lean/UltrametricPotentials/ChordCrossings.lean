import ChordTiles
/-! The finite ordered set of genuine crossings and the single material
face traversed between successive times, including the end intervals. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j a b c d : ℕ} {M : Model n} {s t u : ℝ} {U V : Set M.Space}

/-- A crossing is a common point of two different material faces. -/
def CrossAt (M : Model n) (i j : ℕ) (t : ℝ) : Prop :=
  t ∈ Set.Ioo (0:ℝ) 1 ∧ ∃ U ∈ M.faces, ∃ V ∈ M.faces,
    U ≠ V ∧ traceAt M i j t ∈ U ∩ V

def Gap (M : Model n) (i j : ℕ) (s t : ℝ) : Prop :=
  0 ≤ s ∧ s < t ∧ t ≤ 1 ∧ ∀ r ∈ Set.Ioo s t, ¬ CrossAt M i j r

theorem Gap.one_tile (g : Gap M i j s t) :
    ∃ U ∈ M.faces, ∀ r ∈ Set.Icc s t, traceAt M i j r ∈ U := by
  obtain ⟨l,st,r,no⟩ := g
  obtain ⟨u,su,ut⟩ := exists_between st
  obtain ⟨U,m,x⟩ := M.polygon.mesh.tree.cover (traceAt M i j u) (Set.mem_univ _)
  have total := color_span (M:=M) l r ⟨su,ut⟩ (· = U) m x rfl
  refine ⟨U,m,?_⟩
  have step : ∀ v ∈ Set.Ioo s t, ∀ A ∈ M.faces, ∀ B ∈ M.faces,
      traceAt M i j v ∈ A ∩ B → A = U → B = U := by
    intro v hv A ma B mb z eq
    subst A
    by_contra ne
    exact no v hv ⟨Set.Ioo_subset_Ioo l r hv,U,ma,B,mb,Ne.symm ne,z⟩
  intro v hv
  obtain ⟨W,_,e,rfl⟩ := total step v hv
  exact e

theorem two_zeros {a b i j : Plane} (ne : s ≠ t)
    (l : area a b (point i j s) = 0) (r : area a b (point i j t) = 0) :
    area a b i = 0 ∧ area a b j = 0 := by
  rw [along] at l r
  have e : area a b j - area a b i = 0 := by
    apply (mul_eq_zero.mp (show (s-t) * (area a b j - area a b i) = 0 by
      linear_combination l - r)).resolve_left (sub_ne_zero.mpr ne)
  rw [sub_eq_zero.mp e] at l ⊢
  constructor <;> linear_combination l

namespace Missing
variable (h : Missing M i j)
include h

theorem crossing_exists : ∃ t, CrossAt M i j t := by
  obtain ⟨t,ht,U,m,V,k,x,y,z⟩ := change_cell (F:=M.faces)
    (P:=traceAt M i j) (M.cat.continuous_seg _ _) M.polygon.closed
    (fun z => M.polygon.mesh.tree.cover z (Set.mem_univ _))
    (fun U => traceAt M i j 0 ∈ U) (fun _ _ a => a) (fun _ m b a => h.separate m a b)
  exact ⟨t,ht,U,m,V,k,fun e => y (e ▸ x),z⟩

theorem unique_time (m : U ∈ M.faces) (k : V ∈ M.faces) (ne : U ≠ V)
    (hs : s ∈ Set.Ioo (0:ℝ) 1) (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (x : traceAt M i j s ∈ U ∩ V) (y : traceAt M i j t ∈ U ∩ V) : s = t := by
  obtain ⟨a,b,c,d,ab,bn,_,_,_,_,_,g,_,_,_,eq⟩ :=
    M.shared_indices m k ne x (h.unmarked hs)
  have onLine (r) (hr : r ∈ Set.Ioo (0:ℝ) 1) (z : traceAt M i j r ∈ U ∩ V) :
      area (M.p a) (M.p b) (point (M.p i) (M.p j) r) = 0 := by
    obtain ⟨v,_,e⟩ := M.inner_edge ab bn (eq ▸ z) (h.unmarked hr)
    rw [← h.develop (Set.Ioo_subset_Icc_self hr),e,collinear]
  by_contra e
  exact h.transverse ⟨ab,_,g,by simp,by simp⟩ hs (eq ▸ x)
    (two_zeros e (onLine _ hs x) (onLine _ ht y))

theorem finite_crossings : {t | CrossAt M i j t}.Finite := by
  let meet (U V : Set M.Space) := {t | t ∈ Set.Ioo (0:ℝ) 1 ∧ U ≠ V ∧ traceAt M i j t ∈ U ∩ V}
  have pair (U) (m : U ∈ M.faces) (V) (k : V ∈ M.faces) : (meet U V).Finite := by
    apply Set.Subsingleton.finite
    rintro s ⟨hs,ne,x⟩ t ⟨ht,_,y⟩
    exact h.unique_time m k ne hs ht x y
  have fin : (⋃ U ∈ (↑M.faces : Set (Set M.Space)),
      ⋃ V ∈ (↑M.faces : Set (Set M.Space)), meet U V).Finite :=
    M.faces.finite_toSet.biUnion fun U m => M.faces.finite_toSet.biUnion (pair U m)
  apply fin.subset
  rintro t ⟨ht,U,m,V,k,ne,z⟩
  exact Set.mem_iUnion₂.mpr ⟨U,m,Set.mem_iUnion₂.mpr ⟨V,k,ht,ne,z⟩⟩

def knots (h : Missing M i j) : Finset ℝ :=
  insert 0 (insert 1 h.finite_crossings.toFinset)

theorem mem_knots : t ∈ h.knots ↔ t = 0 ∨ t = 1 ∨ CrossAt M i j t := by
  simp [knots]

theorem unit (ht : t ∈ h.knots) : t ∈ Set.Icc (0:ℝ) 1 := by
  rcases h.mem_knots.mp ht with rfl|rfl|v
  · exact ⟨le_rfl,zero_le_one⟩
  · exact ⟨zero_le_one,le_rfl⟩
  exact Set.Ioo_subset_Icc_self v.1

theorem ordered : ∃ L : List ℝ, L.Sorted (· < ·) ∧
    (∀ r, r ∈ L ↔ r = 0 ∨ r = 1 ∨ CrossAt M i j r) ∧
    ∀ s ∈ L, ∀ t ∈ L, s < t → (∀ r ∈ Set.Ioo s t, r ∉ L) →
      ∃ U ∈ M.faces, ∀ r ∈ Set.Icc s t, traceAt M i j r ∈ U := by
  refine ⟨h.knots.sort (· ≤ ·),sort_sorted_lt _,?_,?_⟩
  · intro r; rw [mem_sort,h.mem_knots]
  simp only [mem_sort]
  intro s hs t ht st no
  exact Gap.one_tile ⟨(h.unit hs).1,st,(h.unit ht).2,fun r v e =>
    no r v (h.mem_knots.mpr (.inr (.inr e)))⟩

/-- The first maximum is taken on the finite *ordered* knot set. -/
theorem first_max (f : ℝ → ℝ) (l : f 0 = 0) (r : f 1 = 0)
    (pos : ∀ t, CrossAt M i j t → 0 < f t) :
    ∃ s t u, CrossAt M i j t ∧ Gap M i j s t ∧ Gap M i j t u ∧
      f s < f t ∧ f u ≤ f t ∧
      (∀ v ∈ h.knots, f v ≤ f t) ∧ (∀ v ∈ h.knots, v < t → f v < f t) := by
  obtain ⟨v,hv⟩ := h.crossing_exists
  have mv : v ∈ h.knots := h.mem_knots.mpr (.inr (.inr hv))
  obtain ⟨z,hz,top⟩ := h.knots.exists_max_image f ⟨v,mv⟩
  obtain ⟨t,ht,first⟩ := (h.knots.filter (fun x => f x = f z)).exists_min_image id
    ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩
  obtain ⟨mt,et⟩ := mem_filter.mp ht
  have best (x) (hx : x ∈ h.knots) : f x ≤ f t := (top x hx).trans_eq et.symm
  have early (x) (hx : x ∈ h.knots) (lt : x < t) : f x < f t :=
    lt_of_le_of_ne (best x hx) (fun e => not_le.mpr lt
      (first x (mem_filter.mpr ⟨hx,e.trans et⟩)))
  have good : 0 < f t := (pos v hv).trans_le (best v mv)
  have cross : CrossAt M i j t := by
    rcases h.mem_knots.mp mt with e|e|e
    · exact (good.ne' ((congrArg f e).trans l)).elim
    · exact (good.ne' ((congrArg f e).trans r)).elim
    exact e
  obtain ⟨s,ms,last⟩ := (h.knots.filter (· < t)).exists_max_image id
    ⟨0,mem_filter.mpr ⟨h.mem_knots.mpr (.inl rfl),cross.1.1⟩⟩
  obtain ⟨u,mu,next⟩ := (h.knots.filter (t < ·)).exists_min_image id
    ⟨1,mem_filter.mpr ⟨h.mem_knots.mpr (.inr (.inl rfl)),cross.1.2⟩⟩
  obtain ⟨a,st⟩ := mem_filter.mp ms
  obtain ⟨b,tu⟩ := mem_filter.mp mu
  refine ⟨s,t,u,cross,⟨(h.unit a).1,st,cross.1.2.le,?_⟩,
    ⟨cross.1.1.le,tu,(h.unit b).2,?_⟩,early _ a st,best _ b,best,early⟩
  · exact fun x hx g => not_le.mpr hx.1
      (last x (mem_filter.mpr ⟨h.mem_knots.mpr (.inr (.inr g)),hx.2⟩))
  exact fun x hx g => not_le.mpr hx.2
    (next x (mem_filter.mpr ⟨h.mem_knots.mpr (.inr (.inr g)),hx.1⟩))

end Missing

end UltrametricPotentials.Moments.Flip

