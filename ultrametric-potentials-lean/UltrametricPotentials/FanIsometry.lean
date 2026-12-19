import FanOrder
import FanWalk

/-!
# The fan has Euclidean distances between all its corners

For each chord, cross the spokes in index order. Every successive pair
of marked intersections belongs to one closed triangle in the abstract
fan. The costs telescope to the Euclidean distance of the endpoints.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Perturb
open Intrinsic Set
variable {p : ℕ → Plane} {n i j k : ℕ}

theorem corner_end (a b : Plane) : point a b 1 = b := by
  simp [point,lin]

theorem corner_start (a b : Plane) : point a b 0 = a := by
  simp [point,lin]

theorem PositivePolygon.crossing (h : PositivePolygon p n)
    (hi : 0 < i) (ik : i < k) (kj : k ≤ j) (jn : j ≤ n) :
    ∃ t u : ℝ, u ∈ Ioc (0:ℝ) 1 ∧ point (p i) (p j) t = point (p 0) (p k) u ∧
      (k = j → t = 1 ∧ u = 1) := by
  rcases kj.eq_or_lt with eq|lt
  · subst k
    exact ⟨1,1,⟨zero_lt_one,le_rfl⟩,by rw [corner_end,corner_end],fun _ => ⟨rfl,rfl⟩⟩
  obtain ⟨t,_,u,hu,e⟩ := h.spoke_meet hi ik lt jn
  exact ⟨t,u,⟨hu.1,hu.2.le⟩,e,fun eq => (lt.ne eq).elim⟩

theorem PositivePolygon.walk_to (h : PositivePolygon p n)
    (hi : 0 < i) (ij : i < j) (jn : j ≤ n) (ik : i ≤ k) (kj : k ≤ j) :
    ∃ t u : ℝ, u ∈ Ioc (0:ℝ) 1 ∧ point (p i) (p j) t = point (p 0) (p k) u ∧
      (k = j → t = 1 ∧ u = 1) ∧
      Walk p n (corner i) (radial k u) (t * lengths p i j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases ik.eq_or_lt with eq|lt
    · subst i
      exact ⟨0,1,⟨zero_lt_one,le_rfl⟩,by rw [corner_start,corner_end],
        fun e => (ij.ne e).elim,by rw [radial_one,zero_mul]; exact .start⟩
    obtain ⟨s,v,hv,left,_,w⟩ := ih (by omega) (by omega)
    obtain ⟨t,u,hu,right,last⟩ := h.crossing hi lt kj jn
    have kp : 0 < k := by omega
    have kn : k < n := by omega
    have st := crossing_order (h.at_root hi ij jn) (h.at_root kp (Nat.lt_succ_self k) kn)
      hv.1 hu.1 left right
    have a := radial_face kp (Or.inl (rfl : k = k)) (show v ∈ Icc (0:ℝ) 1 from ⟨hv.1.le,hv.2⟩)
    have b := radial_face kp (Or.inr (rfl : k+1 = k+1)) (show u ∈ Icc (0:ℝ) 1 from ⟨hu.1.le,hu.2⟩)
    have next := w.step kp kn a b
    rw [position_radial p kn.le,position_radial p kn,← left,← right,segment_length _ _ st.le] at next
    have cost : s * lengths p i j + (t-s) * length (p i) (p j) = t * lengths p i j := by
      unfold lengths; ring
    rw [cost] at next
    exact ⟨t,u,hu,right,last,next⟩

theorem PositivePolygon.ordered_walk (h : PositivePolygon p n) (ij : i < j) (jn : j ≤ n) :
    Walk p n (corner i) (corner j) (lengths p i j) := by
  rcases (Nat.zero_le i).eq_or_lt with e|hi
  · subst i
    have ex : ∃ k, 0 < k ∧ k < n ∧ (j = k ∨ j = k+1) := by
      have size := h.1
      rcases jn.eq_or_lt with eq|lt
      · exact ⟨n-1,by omega,by omega,Or.inr (by omega)⟩
      · exact ⟨j,ij,lt,Or.inl rfl⟩
    obtain ⟨k,hk,kn,near⟩ := ex
    have w := face_step p hk kn (corner_face hk (Or.inl rfl)) (corner_face hk (Or.inr near))
    rw [position_corner p (Nat.zero_le n),position_corner p jn] at w
    exact w
  obtain ⟨t,u,_,_,last,w⟩ := h.walk_to hi ij jn ij.le le_rfl
  rw [(last rfl).1,(last rfl).2,one_mul,radial_one] at w
  exact w

theorem PositivePolygon.walk (h : PositivePolygon p n) (hi : i ≤ n) (hj : j ≤ n) :
    Walk p n (corner i) (corner j) (lengths p i j) := by
  rcases lt_trichotomy i j with lt|eq|gt
  · exact h.ordered_walk lt hj
  · subst j
    have zero : lengths p i i = 0 := by simp [lengths,length,distSq]
    rw [zero]
    exact .start
  · rw [lengths,length_symmetric]
    exact (h.ordered_walk gt hi).reverse

theorem PositivePolygon.fan_distance (h : PositivePolygon p n) (hi : i ≤ n) (hj : j ≤ n) :
    fanDist p n i j = lengths p i j :=
  realized hi hj (h.walk hi hj)

theorem PositivePolygon.fan_squared (h : PositivePolygon p n) (hi : i ≤ n) (hj : j ≤ n) :
    fanDist p n i j ^ 2 = distSq (p i) (p j) := by
  rw [h.fan_distance hi hj]; exact length_sq _ _

end UltrametricPotentials.Moments.Perturb
