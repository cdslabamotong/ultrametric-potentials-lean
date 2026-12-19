import FlipDescent
/-! Propagation on the material disk. If a chord runs along an edge in
a neighborhood of an interior point, both endpoints lie on that edge. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j a b c d : ℕ} {M : Model n} {s t u : ℝ} {U V : Set M.Space}

structure Missing (M : Model n) (i j : ℕ) : Prop where
  ij : i < j
  jn : j ≤ n
  visible : VisibleDiagonal M.dev M.marks M.mark n i j
  absent : ¬ Link M.pattern.faces i j

def traceAt (M : Model n) (i j : ℕ) (t : ℝ) := M.cat.seg (M.mark i) (M.mark j) t

namespace Missing
variable (h : Missing M i j)
include h

theorem bound : i ≤ n := h.ij.le.trans h.jn

theorem clear : Clear M.marks (M.mark i) (M.mark j) :=
  fun z m bt => h.visible.2 z bt (.inl m)

theorem distinct : M.mark i ≠ M.mark j := fun e => h.ij.ne (M.distinct h.bound h.jn e)

theorem apart : M.p i ≠ M.p j := by
  have e := h.visible.1
  unfold Straight at e
  rw [M.dev_mark h.bound,M.dev_mark h.jn] at e
  intro same
  have pos := pow_pos (dist_pos.mpr h.distinct) 2
  rw [← e,same] at pos
  simp [distSq] at pos

theorem unmarked (ht : t ∈ Set.Ioo (0:ℝ) 1) : traceAt M i j t ∉ M.marks :=
  h.clear.open_point M.cat h.distinct ht

theorem develop (ht : t ∈ Set.Icc (0:ℝ) 1) :
    M.dev (traceAt M i j t) = point (M.p i) (M.p j) t := by
  have e := developed_segment (M.charts.development M.cat) M.cat h.visible.1 ht
  rw [M.dev_mark h.bound,M.dev_mark h.jn] at e
  exact e

theorem separate (m : U ∈ M.faces) (x : traceAt M i j 0 ∈ U)
    (y : traceAt M i j 1 ∈ U) : False := by
  obtain ⟨A,g,rfl⟩ := M.mem_faces.mp m
  rw [traceAt,M.cat.start] at x
  rw [traceAt,M.cat.stop] at y
  exact h.absent ⟨h.ij,A,g,(M.mark_tile h.bound).mp x,(M.mark_tile h.jn).mp y⟩

end Missing

/-- A color of faces that cannot be exited in the open interval
covers the closed interval as soon as it occurs in the open interval. -/
theorem color_span (hs : 0 ≤ s) (hu : u ≤ 1) (ht : t ∈ Set.Ioo s u)
    (color : Set M.Space → Prop) (m : U ∈ M.faces) (x : traceAt M i j t ∈ U) (p : color U)
    (keep : ∀ r ∈ Set.Ioo s u, ∀ A ∈ M.faces, ∀ B ∈ M.faces,
      traceAt M i j r ∈ A ∩ B → color A → color B) :
    ∀ r ∈ Set.Icc s u, ∃ A ∈ M.faces, traceAt M i j r ∈ A ∧ color A := by
  let span (q : Set M.Space → Prop) :=
    ⋃ W ∈ (↑(M.faces.filter q) : Set (Set M.Space)), Set.Icc s u ∩ traceAt M i j ⁻¹' W
  have closed (q) : IsClosed (span q) := by
    have cont : ContinuousOn (traceAt M i j) (Set.Icc s u) :=
      (M.cat.continuous_seg _ _).mono (Set.Icc_subset_Icc hs hu)
    exact (M.faces.filter q).finite_toSet.isClosed_biUnion fun W g =>
      cont.preimage_isClosed_of_isClosed isClosed_Icc (M.closed (mem_filter.mp g).1)
  have mem (q) (r) (hr : r ∈ Set.Icc s u) :
      r ∈ span q ↔ ∃ A ∈ M.faces, traceAt M i j r ∈ A ∧ q A := by
    simp only [span,Set.mem_iUnion,mem_coe,mem_filter,Set.mem_inter_iff,hr,
      true_and,Set.mem_preimage]
    exact ⟨fun ⟨A,⟨l,o⟩,e⟩ => ⟨A,l,e,o⟩,fun ⟨A,l,e,o⟩ => ⟨A,⟨l,o⟩,e⟩⟩
  let opp := fun W => ¬ color W
  have cover : Set.Ioo s u ⊆ span color ∪ span opp := by
    intro r hr
    obtain ⟨W,g,v⟩ := M.polygon.mesh.tree.cover (traceAt M i j r) (Set.mem_univ _)
    by_cases w : color W
    · exact .inl ((mem _ _ (Set.Ioo_subset_Icc_self hr)).mpr ⟨W,g,v,w⟩)
    exact .inr ((mem _ _ (Set.Ioo_subset_Icc_self hr)).mpr ⟨W,g,v,w⟩)
  have sub : Set.Ioo s u ⊆ span color := by
    intro r hr
    rcases cover hr with l|l
    · exact l
    obtain ⟨z,hz,f,g⟩ := isPreconnected_closed_iff.mp isPreconnected_Ioo _ _
      (closed _) (closed _) cover
      ⟨t,ht,(mem _ _ (Set.Ioo_subset_Icc_self ht)).mpr ⟨U,m,x,p⟩⟩ ⟨r,hr,l⟩
    obtain ⟨A,ma,va,ca⟩ := (mem _ _ (Set.Ioo_subset_Icc_self hz)).mp f
    obtain ⟨B,mb,vb,cb⟩ := (mem _ _ (Set.Ioo_subset_Icc_self hz)).mp g
    exact (cb (keep z hz A ma B mb ⟨va,vb⟩ ca)).elim
  have total := closure_minimal sub (closed color)
  rw [closure_Ioo (ht.1.trans ht.2).ne] at total
  exact fun r hr => (mem _ _ hr).mp (total hr)

theorem endpoints_of_edge {z : M.Space} (ab : a < b) (bn : b ≤ n)
    (m : U ∈ M.faces) (out : z ∉ M.marks) (x : z ∈ M.tile {a,b}) (y : z ∈ U) :
    M.mark a ∈ U ∧ M.mark b ∈ U := by
  obtain ⟨A,g,rfl⟩ := M.mem_faces.mp m
  have both : z ∈ M.tile ({a,b} ∩ A) := by rw [← M.tile_inter]; exact ⟨x,y⟩
  obtain ⟨k,l,kl,p,q⟩ := M.supported_pair both out
    (Finset.Subset.trans inter_subset_right (M.pattern.face_bound g))
  obtain ⟨ka,km⟩ := mem_inter.mp p
  obtain ⟨la,lm⟩ := mem_inter.mp q
  simp only [mem_insert,mem_singleton] at ka la
  have ek : k = a := by omega
  have el : l = b := by omega
  exact ⟨(M.mark_tile (ab.le.trans bn)).mpr (ek ▸ km),(M.mark_tile bn).mpr (el ▸ lm)⟩

theorem on_material_side {z : M.Space} (ab : a < b) (bn : b ≤ n)
    (m : U ∈ M.faces) (ma : M.mark a ∈ U) (mb : M.mark b ∈ U)
    (x : z ∈ U) (flat : area (M.p a) (M.p b) (M.dev z) = 0) : z ∈ M.tile {a,b} := by
  obtain ⟨A,g,rfl⟩ := M.mem_faces.mp m
  obtain ⟨k,ka,kb,rfl⟩ := third_corner M.pattern.split g ab
    ((M.mark_tile (ab.le.trans bn)).mp ma) ((M.mark_tile bn).mp mb)
  have e := face_height ab ka kb (show M.raw z ∈ simplex {a,b,k} from x)
    (M.pattern.face_bound g) M.p
  have zero := (mul_eq_zero.mp (e.symm.trans flat)).resolve_right (area_ne M.pos g ab.ne ka kb)
  apply supported (show M.raw z ∈ simplex {a,b,k} from x)
  intro l hl ne
  simp only [mem_insert,mem_singleton] at hl ⊢
  exact hl.imp_right (fun h => h.resolve_right (fun r => ne (r.symm ▸ zero)))

theorem Missing.transverse (h : Missing M i j) (edge : Link M.pattern.faces a b)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (x : traceAt M i j t ∈ M.tile {a,b}) :
    ¬ (area (M.p a) (M.p b) (M.p i) = 0 ∧ area (M.p a) (M.p b) (M.p j) = 0) := by
  rintro ⟨l,r⟩
  have bn := M.link_bound edge
  obtain ⟨ab,A,g,ma,mb⟩ := edge
  have an := ab.le.trans bn
  let color := fun U : Set M.Space => M.mark a ∈ U ∧ M.mark b ∈ U
  have total := color_span (M:=M) le_rfl le_rfl ht color (M.tile_mem g)
    (M.tile_mono (pair_subset ma mb) x) ⟨(M.mark_tile an).mpr ma,(M.mark_tile bn).mpr mb⟩
  have step : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∀ U ∈ M.faces, ∀ V ∈ M.faces,
      traceAt M i j s ∈ U ∩ V → color U → color V := by
    intro s hs U m V k y w
    apply endpoints_of_edge ab bn k (h.unmarked hs) _ y.2
    apply on_material_side ab bn m w.1 w.2 y.1
    rw [h.develop (Set.Ioo_subset_Icc_self hs),along,l,r]; ring
  have ends (s) (hs : s ∈ Set.Icc (0:ℝ) 1) : traceAt M i j s ∈ M.tile A := by
    obtain ⟨U,m,y,w⟩ := total step s hs
    apply M.tile_mono (pair_subset ma mb)
    apply on_material_side ab bn m w.1 w.2 y
    rw [h.develop hs,along,l,r]; ring
  exact h.separate (M.tile_mem g) (ends _ ⟨le_rfl,zero_le_one⟩) (ends _ ⟨zero_le_one,le_rfl⟩)

end UltrametricPotentials.Moments.Flip

