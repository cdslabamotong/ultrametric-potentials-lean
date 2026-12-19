import IndexedSeams
/-! Transfer finite walks, marked corners, and triangular charts to the
quotient. Every recursive edge now gives an actual side of a closed cell. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Realize
open Intrinsic Perturb Vary Collapse Present Reduce Finset
open scoped Classical
variable {n i j k l m r a b c d : ℕ} {K H : Faces} {A B I J : Finset ℕ}
    {x y : Node} {p : Config} {T : Pattern n} {t : ℝ}

namespace Model
variable (M : Model n)
variable {u v z : M.Space} {U V : Set M.Space}

theorem broken {s : ℝ} (path : Vary.Path (cells M.pattern.faces) (position M.p n) x y s) :
    BrokenLine M.faces (M.put x) (M.put y) s := by
  induction path with
  | start => exact .start
  | step _ m hx hy ih =>
    obtain ⟨A,h,rfl⟩ := mem_image.mp m
    rw [← M.put_dist h hx hy]
    exact ih.step (M.tile_mem h) (M.put_tile h (Finset.Subset.refl _) hx)
      (M.put_tile h (Finset.Subset.refl _) hy)

theorem dist_raw (x y : M.Space) : dist x y =
    travel (cells M.pattern.faces) (position M.p n) (M.raw x) (M.raw y) := by
  have e := M.pattern.boundary.projection_dist M.p
    ⟨M.raw x,M.raw_mem x⟩ ⟨M.raw y,M.raw_mem y⟩
  have z (u : M.Space) :
      M.pattern.boundary.project M.p ⟨M.raw u,M.raw_mem u⟩ = u :=
    (M.pattern.boundary.projection_onto M.p u).choose_spec
  rw [z x,z y] at e
  exact e

theorem intrinsic : LengthMetric M.faces := by
  intro x y ε pos
  let S := {s | Vary.Path (cells M.pattern.faces) (position M.p n) (M.raw x) (M.raw y) s}
  have ne : S.Nonempty := M.pattern.boundary.join (M.raw_mem x) (M.raw_mem y) _
  have eq : sInf S = dist x y := (M.dist_raw x y).symm
  obtain ⟨s,h,lt⟩ := exists_lt_of_csInf_lt ne (eq.trans_lt (lt_add_of_pos_right _ pos))
  have g := M.broken h
  rw [M.put_raw,M.put_raw] at g
  exact ⟨s,g,lt⟩

theorem face_chart (ij : i < j) (jk : j < k) (kn : k ≤ n)
    (ha : ({i,j,k} : Finset ℕ) ∈ M.pattern.faces) :
    Triangle M.dev M.mark n (M.tile {i,j,k}) i j k := by
  have inn : i ≤ n := by omega
  have jn : j ≤ n := by omega
  refine ⟨⟨inn,jn,kn⟩,fun l hl => ?_,?_,?_⟩
  · simp only [M.mark_tile hl,mem_insert,mem_singleton]
  · rw [M.dev_mark inn,M.dev_mark jn,M.dev_mark kn]
    exact M.pos i j k ij jk ha
  intro x hx
  obtain ⟨s,t,hs,ht,st,e⟩ := simplex_node ij jk (show M.raw x ∈ simplex {i,j,k} from hx)
  refine ⟨s,t,hs,ht,st,?_⟩
  rw [M.dev_mark inn,M.dev_mark jn,M.dev_mark kn,dev,e,node_place M.p inn jn kn]

theorem matching : Matches M.dev M.mark M.faces M.pattern := by
  constructor
  · intro W h
    obtain ⟨A,m,rfl⟩ := M.mem_faces.mp h
    obtain ⟨i,j,k,_,ij,jk,kn,rfl⟩ := M.pattern.split.face m
    exact ⟨i,j,k,ij,jk,m,M.face_chart ij jk kn m⟩
  intro A m
  exact ⟨_,M.tile_mem m,fun _ hi => M.mark_tile hi⟩

theorem link_bound (e : Link M.pattern.faces l r) : r ≤ n := by
  obtain ⟨_,A,m,_,h⟩ := e
  exact mem_vertices.mp (M.pattern.face_bound m h)

def triangulation : Triangulation (M.dev ∘ M.mark) n where
  edge := Link M.pattern.faces
  root := ⟨M.pattern.boundary.size,M.pattern.split.base M.pattern.size⟩
  split := by
    intro l r e big
    obtain ⟨k,lk,kr,m⟩ := link_face M.pattern.split e big
    have rn := M.link_bound e
    exact ⟨k,lk,kr,⟨lk,_,m,by simp,by simp⟩,⟨kr,_,m,by simp,by simp⟩,
      (M.face_chart lk kr rn m).positive⟩

theorem edge (e : M.triangulation.edge l r) :
    ∃ U ∈ M.faces, M.mark l ∈ U ∧ M.mark r ∈ U := by
  have rn := M.link_bound e
  obtain ⟨lt,A,m,lo,hi⟩ := (show Link M.pattern.faces l r from e)
  exact ⟨_,M.tile_mem m,(M.mark_tile (lt.le.trans rn)).mpr lo,(M.mark_tile rn).mpr hi⟩

theorem order (e : M.triangulation.edge l r) (m : U ∈ M.faces)
    (inside : InsideArc l r M.mark U) (bn : b ≤ n) (z : M.mark b ∈ U) :
    l ≤ b ∧ b ≤ r := by
  obtain ⟨A,h,rfl⟩ := M.mem_faces.mp m
  obtain ⟨i,li,ir,m⟩ := inside
  exact confines M.pattern.split e h ((M.mark_tile (ir.le.trans (M.link_bound e))).mp m)
    li ir ((M.mark_tile bn).mp z)

end Model

end UltrametricPotentials.Moments.Realize
