import SplitDiagonal
/-! A walk in a child disk gives a walk of exactly the same length in the parent material disk. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j k l m r a b : ℕ} {M : Model n} {H : Pattern n} {p : Config}
  {A B C : Arm (Fin (n+1))} {L R : Faces} {I J : Finset ℕ}

variable {T : Pattern m} {c : ℝ}

/-- Compare with the infimum by testing all finite face walks. -/
theorem bound_by_walks {X : Type*} [MetricSpace X] {F : Finset (Set X)}
    (h : LengthMetric F) (x y : X)
    (bound : ∀ s, BrokenLine F x y s → c ≤ s) : c ≤ dist x y := by
  by_contra! lt
  obtain ⟨s,w,small⟩ := h x y (c-dist x y) (sub_pos.mpr lt)
  exact (not_lt_of_ge (bound s w)) (by linarith only [small])

namespace Part
variable (s : Part M a b T A)

theorem face_dist (f : I ∈ T.faces)
    {x y : s.child.Space} (u : x ∈ s.child.tile I) (v : y ∈ s.child.tile I) :
    dist (s.embed x) (s.embed y) = dist x y := by
  have h : I.image (around n a) ∈ M.pattern.faces := s.faces (mem_image_of_mem _ f)
  have l : s.embed x ∈ M.tile (I.image (around n a)) := by
    rw [← s.on_tile f]
    exact ⟨x,u,rfl⟩
  have r : s.embed y ∈ M.tile (I.image (around n a)) := by
    rw [← s.on_tile f]
    exact ⟨y,v,rfl⟩
  rw [M.tile_dist h l r,s.develop,s.develop,s.child.tile_dist f u v]

theorem map_face {U : Set s.child.Space} (h : U ∈ s.child.faces) :
    s.embed '' U ∈ M.faces ∧
    ∀ x ∈ U, ∀ y ∈ U, dist (s.embed x) (s.embed y) = dist x y := by
  obtain ⟨I,f,rfl⟩ := s.child.mem_faces.mp h
  rw [s.on_tile f]
  exact ⟨M.tile_mem (s.faces (mem_image_of_mem _ f)),fun _ u _ v => s.face_dist f u v⟩

theorem lift_walk {x y : s.child.Space} (w : BrokenLine s.child.faces x y c) :
    BrokenLine M.faces (s.embed x) (s.embed y) c := by
  induction w with
  | start => exact .start
  | @step u v l W _ h ux vy ih =>
    obtain ⟨face,eq⟩ := s.map_face h
    rw [← eq u ux v vy]
    exact ih.step face ⟨u,ux,rfl⟩ ⟨v,vy,rfl⟩

/-- The lower-bound direction of Task C2 holds for every Part, without
needing the opposite piece or any hypothesis on corner weights. -/
theorem distance_le (x y : s.child.Space) :
    dist (s.embed x) (s.embed y) ≤ dist x y :=
  bound_by_walks s.child.intrinsic x y fun _ w => (s.lift_walk w).bound

include s in
theorem corner_le (hk : k ≤ m) (hl : l ≤ m) :
    cornerDist M.pattern.faces n M.p (around n a k) (around n a l) ≤
      cornerDist T.faces m (place M.p ∘ visit n a) k l := by
  have h := s.distance_le (s.child.mark k) (s.child.mark l)
  rw [s.mark hk,s.mark hl,M.dist_mark (around_bound s.start (hk.trans s.smaller.le))
    (around_bound s.start (hl.trans s.smaller.le)),s.child.dist_mark hk hl] at h
  exact h

include s in
theorem base_length :
    cornerDist T.faces m (place M.p ∘ visit n a) 0 m = length (M.p a) (M.p b) := by
  change cornerDist T.faces m s.child.p 0 m = _
  rw [side_distance T _ T.boundary.size le_rfl (.inr ⟨rfl,rfl⟩),
    s.toPiece.endpoints.1,s.toPiece.endpoints.2]

include s in
theorem closing_length :
    cornerDist T.faces m (place M.p ∘ visit n a) m 0 = length (M.p a) (M.p b) := by
  change cornerDist T.faces m s.child.p m 0 = _
  rw [rim_distance T _ (.inr ⟨rfl,rfl⟩),s.toPiece.endpoints.1,s.toPiece.endpoints.2,
    length_symmetric]

end Part

end UltrametricPotentials.Moments.Flip
