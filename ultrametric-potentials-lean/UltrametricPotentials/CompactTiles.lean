import MaterialDisk
/-! Every supported subsimplex of a face is a compact Euclidean cell.
The product topology is used only to parametrize abstract points. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Realize
open Intrinsic Perturb Vary Collapse Present Reduce Finset
open scoped Classical
variable {n i j k l m r a b c d : ℕ} {K H : Faces} {A B I J : Finset ℕ}
    {x y : Node} {p : Config} {T : Pattern n} {t : ℝ}

open Filter Topology

theorem simplex_compact (I : Finset ℕ) : IsCompact (simplex I) := by
  have box : IsCompact {x : Node | ∀ i, x i ∈ Set.Icc (0:ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  have closed : IsClosed (simplex I) := by
    unfold simplex
    simp only [Set.setOf_and,Set.setOf_forall]
    refine IsClosed.inter (isClosed_iInter (fun i =>
      isClosed_le continuous_const (continuous_apply i))) (IsClosed.inter ?_ ?_)
    · exact isClosed_eq (continuous_finset_sum I (fun i _ => continuous_apply i)) continuous_const
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const
  apply box.of_isClosed_subset closed
  intro x hx i
  refine ⟨hx.1 i,?_⟩
  by_cases m : i ∈ I
  · exact (single_le_sum (f:=x) (fun j _ => hx.1 j) m).trans_eq hx.2.1
  rw [hx.2.2 i m]
  exact zero_le_one

theorem coordinate_distance (p : Config) (n : ℕ) (a : Plane) :
    Continuous (fun x => length (position p n x) a) := by
  have u : Continuous (fun x => (position p n x).1) :=
    continuous_finset_sum (vertices n) (fun i _ => (continuous_apply i).mul (continuous_const (y := (p i).1)))
  have v : Continuous (fun x => (position p n x).2) :=
    continuous_finset_sum (vertices n) (fun i _ => (continuous_apply i).mul (continuous_const (y := (p i).2)))
  exact (((u.sub continuous_const).pow 2).add ((v.sub continuous_const).pow 2)).sqrt

theorem simplex_mix (hx : x ∈ simplex A) (hy : y ∈ simplex A)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (fun i => (1-t)*x i+t*y i) ∈ simplex A := by
  refine ⟨fun i => blend ht (hx.1 i) (hy.1 i),?_,?_⟩
  · rw [sum_add_distrib,← mul_sum,← mul_sum,hx.2.1,hy.2.1]; ring
  intro i h
  simp [hx.2.2 _ h,hy.2.2 _ h]

namespace Model
variable (M : Model n)
variable {u v z : M.Space} {U V : Set M.Space}

theorem continuous_put (ha : A ∈ M.pattern.faces) :
    ContinuousOn M.put (simplex A) := by
  intro x hx
  apply tendsto_iff_dist_tendsto_zero.mpr
  have c := (coordinate_distance M.p n (position M.p n x)).tendsto x
  rw [len_zero] at c
  apply (tendsto_nhdsWithin_of_tendsto_nhds c).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (M.put_dist ha hy hx).symm

theorem compact_tile (ha : A ∈ M.pattern.faces) (sub : I ⊆ A) :
    IsCompact (M.tile I) := by
  have eq : M.tile I = M.put '' simplex I := by
    ext z
    constructor
    · intro h; exact ⟨M.raw z,h,M.put_raw _⟩
    rintro ⟨x,hx,rfl⟩
    exact M.put_tile ha sub hx
  rw [eq]
  exact (simplex_compact I).image_of_continuousOn
    ((M.continuous_put ha).mono (fun _ h => enlarge h sub))

theorem tile_cell (ha : A ∈ M.pattern.faces) (sub : I ⊆ A) : Cell M.dev (M.tile I) := by
  constructor
  · intro x hx y hy
    rw [Straight,M.tile_dist ha (M.tile_mono sub hx) (M.tile_mono sub hy),length_sq]
  intro x hx y hy t ht
  let w : Node := fun i => (1-t)*M.raw x i + t*M.raw y i
  have h : w ∈ simplex I := simplex_mix hx hy ht
  refine ⟨_,M.put_tile ha sub h,?_⟩
  rw [M.dev_put ha (enlarge h sub)]
  exact place_sum M.p n (M.raw x) (M.raw y) w t (fun _ => rfl)

theorem closed (h : U ∈ M.faces) : IsClosed U := by
  obtain ⟨A,m,rfl⟩ := M.mem_faces.mp h
  exact (M.compact_tile m (Finset.Subset.refl _)).isClosed

theorem cell (h : U ∈ M.faces) : Cell M.dev U := by
  obtain ⟨A,m,rfl⟩ := M.mem_faces.mp h
  exact M.tile_cell m (Finset.Subset.refl _)

theorem compact : IsCompact (Set.univ : Set M.Space) := by
  have eq : (Set.univ : Set M.Space) = ⋃ A : ↥M.pattern.faces, M.tile A.val := by
    ext z
    refine ⟨fun _ => ?_,fun _ => Set.mem_univ _⟩
    obtain ⟨A,m,h⟩ := M.raw_mem z
    exact Set.mem_iUnion.mpr ⟨⟨A,m⟩,h⟩
  rw [eq]
  exact isCompact_iUnion fun A => M.compact_tile A.property (Finset.Subset.refl _)

end Model

end UltrametricPotentials.Moments.Realize
