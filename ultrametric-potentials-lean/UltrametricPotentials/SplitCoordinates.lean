import SplitBoundary
/-! Reindex material coordinates by extending by zero off one arc. No comparison of the two intrinsic metrics is needed. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j k l m r a b : ℕ} {M : Model n} {H : Pattern n} {p : Config}
  {A B C : Arm (Fin (n+1))} {L R : Faces} {I J : Finset ℕ}

variable {T : Pattern m} {x y : Node}

/-- Push the local barycentric coordinates onto their original symbols. -/
def spread (n a m : ℕ) (x : Node) : Node :=
  fun u => ∑ k ∈ vertices m, if around n a k = u then x k else 0

def gather (n a m : ℕ) (x : Node) : Node :=
  fun k => if k ≤ m then x (around n a k) else 0

theorem spread_continuous (n a m : ℕ) : Continuous (spread n a m) := by
  apply continuous_pi
  intro u
  apply continuous_finset_sum
  intro k _
  by_cases h : around n a k = u
  · simpa only [if_pos h] using (continuous_apply k : Continuous (fun x : Node => x k))
  simp only [if_neg h]
  exact continuous_const

theorem spread_zero (notin : k ∉ (vertices m).image (around n a)) (x : Node) :
    spread n a m x k = 0 := by
  apply Finset.sum_eq_zero
  intro l hl
  exact if_neg (fun e => notin (mem_image.mpr ⟨l,hl,e⟩))

namespace Piece
variable (s : Piece n p a b T A)
include s

theorem inject : Set.InjOn (around n a) (↑(vertices m) : Set ℕ) := by
  intro k hk l hl e
  exact s.numbering.1 k (mem_vertices.mp hk) l (mem_vertices.mp hl) (congrArg (index n) e)

theorem spread_at (hk : k ≤ m) (x : Node) :
    spread n a m x (around n a k) = x k := by
  unfold spread
  rw [Finset.sum_eq_single_of_mem k (mem_vertices.mpr hk)]
  · exact if_pos rfl
  intro l hl ne
  exact if_neg (fun e => ne (s.inject hl (mem_vertices.mpr hk) e))

theorem gather_spread (hx : x ∈ domain T.faces) : gather n a m (spread n a m x) = x := by
  funext k
  unfold gather
  split
  · exact s.spread_at (by assumption) x
  obtain ⟨I,h,v⟩ := hx
  exact (v.2.2 k (fun z => by have := (T.split.indices h z).2; omega)).symm

theorem spread_gather (hy : y ∈ domain (onArc n a T.faces)) :
    spread n a m (gather n a m y) = y := by
  funext k
  by_cases h : k ∈ (vertices m).image (around n a)
  · obtain ⟨l,u,rfl⟩ := mem_image.mp h
    rw [s.spread_at (mem_vertices.mp u),gather,if_pos (mem_vertices.mp u)]
  obtain ⟨I,v,w⟩ := hy
  rw [spread_zero h]
  exact (w.2.2 k (fun z => by
    obtain ⟨l,hl,e⟩ := arc_corner v z
    exact h (mem_image.mpr ⟨l,mem_vertices.mpr hl,e⟩))).symm

theorem spread_simplex (f : I ∈ T.faces) (h : x ∈ simplex I) :
    spread n a m x ∈ simplex (I.image (around n a)) := by
  have sub := T.face_bound f
  refine ⟨?_,?_,?_⟩
  · intro u
    apply sum_nonneg
    intro k _
    split
    · exact h.1 _
    exact le_rfl
  · rw [sum_image (s.inject.mono sub)]
    exact (sum_congr rfl (fun k hk => s.spread_at (mem_vertices.mp (sub hk)) x)).trans h.2.1
  intro u hu
  by_cases t : u ∈ (vertices m).image (around n a)
  · obtain ⟨k,hk,rfl⟩ := mem_image.mp t
    rw [s.spread_at (mem_vertices.mp hk)]
    exact h.2.2 k (fun v => hu (mem_image_of_mem _ v))
  exact spread_zero t _

theorem gather_simplex (f : I ∈ T.faces) (h : y ∈ simplex (I.image (around n a))) :
    gather n a m y ∈ simplex I := by
  have sub := T.face_bound f
  refine ⟨?_,?_,?_⟩
  · intro k
    unfold gather
    split
    · exact h.1 _
    exact le_rfl
  · have e := h.2.1
    rw [sum_image (s.inject.mono sub)] at e
    exact (sum_congr rfl (fun k hk => if_pos (mem_vertices.mp (sub hk)))).trans e
  intro k hk
  unfold gather
  split
  · rename_i km
    apply h.2.2
    intro bad
    obtain ⟨l,v,g⟩ := mem_image.mp bad
    exact hk (s.inject (sub v) (mem_vertices.mpr km) g ▸ v)
  rfl

theorem spread_domain (h : x ∈ domain T.faces) :
    spread n a m x ∈ domain (onArc n a T.faces) := by
  obtain ⟨I,f,hx⟩ := h
  exact ⟨_,mem_image_of_mem _ f,s.spread_simplex f hx⟩

theorem gather_domain (h : y ∈ domain (onArc n a T.faces)) :
    gather n a m y ∈ domain T.faces := by
  obtain ⟨I,f,hy⟩ := h
  obtain ⟨J,g,rfl⟩ := mem_image.mp f
  exact ⟨J,g,s.gather_simplex g hy⟩

theorem spread_sum (x : Node) (f : Plane → ℝ) :
    (∑ k ∈ vertices n, spread n a m x k * f (p k)) =
      ∑ k ∈ vertices m, x k * f ((place p ∘ visit n a) k) := by
  have sub : (vertices m).image (around n a) ⊆ vertices n := by
    intro u h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    exact mem_vertices.mpr (around_bound s.start ((mem_vertices.mp hk).trans s.smaller.le))
  rw [← sum_subset sub (fun u _ h => by rw [spread_zero h,zero_mul]),sum_image s.inject]
  apply sum_congr rfl
  intro k hk
  rw [s.spread_at (mem_vertices.mp hk),s.numbering.2.2.2 k (mem_vertices.mp hk)]

theorem spread_position (x : Node) :
    position p n (spread n a m x) = position (place p ∘ visit n a) m x :=
  Prod.ext (s.spread_sum x Prod.fst) (s.spread_sum x Prod.snd)

theorem spread_corner (hk : k ≤ m) :
    spread n a m (corner k) = corner (around n a k) := by
  funext l
  by_cases h : l ∈ (vertices m).image (around n a)
  · obtain ⟨u,v,rfl⟩ := mem_image.mp h
    rw [s.spread_at (mem_vertices.mp v)]
    simp only [corner,s.inject.eq_iff v (mem_vertices.mpr hk)]
  rw [spread_zero h,corner,if_neg (fun e => h (mem_image.mpr ⟨k,mem_vertices.mpr hk,e.symm⟩))]

end Piece

end UltrametricPotentials.Moments.Flip
