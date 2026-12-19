import PositiveSeparation
/-! The realization uses the existing zero-distance quotient. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Realize
open Intrinsic Perturb Vary Collapse Present Reduce Finset
open scoped Classical
variable {n i j k l m r a b c d : ℕ} {K H : Faces} {A B I J : Finset ℕ}
    {x y : Node} {p : Config} {T : Pattern n} {t : ℝ}

/-- No conditions on the development apart from positive ordered faces. -/
structure Model (n : ℕ) where
  pattern : Pattern n
  p : Config
  pos : StrictFaces pattern.faces p

namespace Model
variable (M : Model n)

abbrev Space := M.pattern.boundary.Space M.p
def raw (z : M.Space) : Node := (M.pattern.boundary.projection_onto M.p z).choose.val
def put : Node → M.Space := projection M.pattern.boundary M.p
def dev (z : M.Space) := position M.p n (M.raw z)
def mark (i : ℕ) := M.put (corner i)
def marks : Finset M.Space := (vertices n).image M.mark
def tile (A : Finset ℕ) : Set M.Space := M.raw ⁻¹' simplex A
def faces : Finset (Set M.Space) := M.pattern.faces.image M.tile
def region (K : Faces) : Set M.Space := M.raw ⁻¹' domain K
variable {u v z : M.Space} {U V : Set M.Space}

theorem raw_mem (z : M.Space) : M.raw z ∈ domain M.pattern.faces :=
  (M.pattern.boundary.projection_onto M.p z).choose.property

theorem put_raw (z : M.Space) : M.put (M.raw z) = z := by
  unfold put
  rw [projected _ _ (M.raw_mem z)]
  exact (M.pattern.boundary.projection_onto M.p z).choose_spec

theorem raw_put (hx : x ∈ domain M.pattern.faces) : M.raw (M.put x) = x := by
  have e : M.pattern.boundary.project M.p ⟨M.raw (M.put x),M.raw_mem _⟩ =
      M.pattern.boundary.project M.p ⟨x,hx⟩ :=
    (M.pattern.boundary.projection_onto M.p (M.put x)).choose_spec.trans
      (projected M.pattern.boundary M.p hx)
  exact congrArg Subtype.val (projection_injective M.pos e)

theorem raw_injective : Function.Injective M.raw :=
  Function.LeftInverse.injective M.put_raw

theorem raw_mark (hi : i ≤ n) : M.raw (M.mark i) = corner i :=
  M.raw_put (M.pattern.boundary.corner_in hi)

theorem dev_mark (hi : i ≤ n) : M.dev (M.mark i) = M.p i := by
  rw [dev,M.raw_mark hi,position_corner M.p hi]

theorem distinct (hi : i ≤ n) (hj : j ≤ n) (e : M.mark i = M.mark j) : i = j := by
  have h := congrArg M.raw e
  rw [M.raw_mark hi,M.raw_mark hj] at h
  have g := congrFun h i
  by_contra bad
  simp [corner,bad] at g

theorem mem_marks : z ∈ M.marks ↔ ∃ i ≤ n, M.mark i = z := by
  simp only [marks,mem_image,mem_vertices]

theorem mark_mem (hi : i ≤ n) : M.mark i ∈ M.marks :=
  M.mem_marks.mpr ⟨i,hi,rfl⟩

theorem mark_tile (hi : i ≤ n) : M.mark i ∈ M.tile A ↔ i ∈ A := by
  rw [tile,Set.mem_preimage,M.raw_mark hi,corner_mem]

theorem mem_faces : U ∈ M.faces ↔ ∃ A ∈ M.pattern.faces, M.tile A = U := mem_image

theorem tile_mem (ha : A ∈ M.pattern.faces) : M.tile A ∈ M.faces :=
  mem_image_of_mem _ ha

theorem tile_mono (h : A ⊆ B) : M.tile A ⊆ M.tile B :=
  fun _ hx => enlarge hx h

theorem tile_inter (A B : Finset ℕ) : M.tile A ∩ M.tile B = M.tile (A ∩ B) := by
  ext z
  constructor
  · rintro ⟨x,y⟩
    apply supported (x:=M.raw z) (I:=A) x
    intro i hi nz
    exact mem_inter.mpr ⟨hi,by by_contra e; exact nz (y.2.2 i e)⟩
  exact fun h => ⟨M.tile_mono inter_subset_left h,M.tile_mono inter_subset_right h⟩

theorem region_mem : z ∈ M.region K ↔ ∃ A ∈ K, z ∈ M.tile A := Iff.rfl

theorem region_full : M.region M.pattern.faces = Set.univ :=
  Set.eq_univ_of_forall M.raw_mem

theorem dist_mark (hi : i ≤ n) (hj : j ≤ n) :
    dist (M.mark i) (M.mark j) = cornerDist M.pattern.faces n M.p i j :=
  projected_corner M.pattern.boundary M.p hi hj

theorem tile_dist (ha : A ∈ M.pattern.faces) (hu : u ∈ M.tile A) (hv : v ∈ M.tile A) :
    dist u v = length (M.dev u) (M.dev v) := by
  have e := M.pattern.boundary.face_distance M.p ha
    ⟨M.raw u,M.raw_mem u⟩ ⟨M.raw v,M.raw_mem v⟩ hu hv
  have z (x : M.Space) :
      M.pattern.boundary.project M.p ⟨M.raw x,M.raw_mem x⟩ = x :=
    (M.pattern.boundary.projection_onto M.p x).choose_spec
  rw [z u,z v] at e
  exact e

theorem put_dist (ha : A ∈ M.pattern.faces) (hx : x ∈ simplex A) (hy : y ∈ simplex A) :
    dist (M.put x) (M.put y) = length (position M.p n x) (position M.p n y) := by
  unfold put
  rw [projected _ _ ⟨A,ha,hx⟩,projected _ _ ⟨A,ha,hy⟩]
  exact M.pattern.boundary.face_distance M.p ha _ _ hx hy

theorem put_tile (ha : A ∈ M.pattern.faces) (h : I ⊆ A) (hx : x ∈ simplex I) :
    M.put x ∈ M.tile I := by
  rw [tile,Set.mem_preimage,M.raw_put ⟨A,ha,enlarge hx h⟩]
  exact hx

theorem dev_put (ha : A ∈ M.pattern.faces) (hx : x ∈ simplex A) :
    M.dev (M.put x) = position M.p n x := by
  rw [dev,M.raw_put ⟨A,ha,hx⟩]

end Model

end UltrametricPotentials.Moments.Realize
