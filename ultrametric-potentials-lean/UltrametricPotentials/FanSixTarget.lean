import FanSixDistance
/-! The target is one closed, filled equilateral face with side length two.
Use barycentric points on two successive sides, at thirds of each side. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UltrametricPotentials.Moments.FanSix
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {i j : ℕ}

def tgt : Config := fun k => if k=1 then (2,0) else if k=2 then (1,r) else (0,0)
theorem positive_target : PositiveFan tgt 2 := by
  refine ⟨by decide,?_⟩
  intro k hk hk'
  have e : k=1 := by omega
  subst k
  norm_num [area,Tight.orient,tgt]
  all_goals linarith only [rp]

def Y : Model 2 := ⟨fanPattern (by decide),tgt,fan_strict positive_target⟩

theorem single : Y.pattern.faces = {fanFace 1} := by
  change fanFaces 2 = _
  decide

theorem target_dist (x y : Y.Space) :
    dist x y = length (Y.dev x) (Y.dev y) := by
  have mem (z : Y.Space) : z ∈ Y.tile (fanFace 1) := by
    obtain ⟨A,m,h⟩ := Y.raw_mem z
    rw [single,mem_singleton] at m
    subst A
    exact h
  exact Y.tile_dist (by rw [single]; simp) (mem x) (mem y)

theorem target_region : Set.range Y.dev = tri (0,0) (2,0) (1,r) := by
  have eq : Y.tile (fanFace 1) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨A,m,h⟩ := Y.raw_mem z
    rw [single,mem_singleton] at m
    subst A
    exact h
  have e := Y.triangle_exact (by decide : 0 < 1) (by decide : 1 < 2)
    (by rw [single]; exact mem_singleton_self _)
  change Y.dev '' Y.tile (fanFace 1) = tri (0,0) (2,0) (1,r) at e
  rwa [eq,Set.image_univ] at e

def u (k : ℕ) : ℝ := if k ≤ 4 then (k-1:ℝ)/3 else (7-k:ℝ)/3
def v (k : ℕ) : ℝ := if k ≤ 4 then 0 else (k-4:ℝ)/3
def rim (k : ℕ) := mix3 (0,0) (2,0) (1,r) (u k) (v k)
def image (k : ℕ) := Y.put (node3 0 1 2 (u k) (v k))

theorem dev_image (lo : 0 < i) (hi : i ≤ 7) : Y.dev (image i) = rim i := by
  have w : 0 ≤ u i ∧ 0 ≤ v i ∧ u i+v i ≤ 1 := by
    have h : (1:ℝ) ≤ i := by exact_mod_cast lo
    have g : (i:ℝ) ≤ 7 := by exact_mod_cast hi
    unfold u v
    split_ifs with he
    · have : (i:ℝ) ≤ 4 := by exact_mod_cast he
      constructor <;> try constructor
      all_goals linarith
    · have : (4:ℝ) < i := by exact_mod_cast (lt_of_not_ge he)
      constructor <;> try constructor
      all_goals linarith
  have h : node3 0 1 2 (u i) (v i) ∈ domain Y.pattern.faces :=
    ⟨fanFace 1,by rw [single]; simp,node_simplex (by decide : 0 < 1) (by decide : 1 < 2)
      w.1 w.2.1 w.2.2⟩
  rw [image,Model.dev,Y.raw_put h,node_place _ (by decide : 0 ≤ 2)
    (by decide : 1 ≤ 2) (by decide : 2 ≤ 2)]
  rfl

theorem normSq (hi : 0 < i) (hi' : i ≤ 7) (hj : 0 < j) (hj' : j ≤ 7) :
    dist (image i) (image j)^2 = distSq (rim i) (rim j) := by
  rw [target_dist,dev_image hi hi',dev_image hj hj',length_sq]

theorem targets :
    rim 1 = (0,0) ∧ rim 4 = (2,0) ∧ rim 7 = (1,r) ∧
    distSq (rim 1) (rim 4) = 4 ∧ distSq (rim 4) (rim 7) = 4 ∧
    distSq (rim 1) (rim 7) = 4 := by
  norm_num [rim,u,v,mix3,distSq]
  all_goals nlinarith only [r2]

theorem centroid (z : Plane) :
    (distSq z (rim 1) + distSq z (rim 4) + distSq z (rim 7))/3 =
      distSq z (1,r/3) + 4/3 := by
  rw [targets.1,targets.2.1,targets.2.2.1]
  simp only [distSq]
  linarith only [r2]

theorem no_center (y : Y.Space) :
    ¬(dist y (image 1) ≤ 1 ∧ dist y (image 4) ≤ 1 ∧ dist y (image 7) ≤ 1) := by
  rintro ⟨a,b,c⟩
  have bound (k : ℕ) (lo : 0 < k) (hi : k ≤ 7) (e : dist y (image k) ≤ 1) :
      distSq (Y.dev y) (rim k) ≤ 1 := by
    have t := (sq_le_sq₀ dist_nonneg zero_le_one).mpr e
    rwa [target_dist,dev_image lo hi,length_sq,one_pow] at t
  linarith only [centroid (Y.dev y),distSq_nonneg (Y.dev y) (1,r/3),
    bound 1 (by decide) (by decide) a,bound 4 (by decide) (by decide) b,
    bound 7 (by decide) (by decide) c]

end UltrametricPotentials.Moments.FanSix
