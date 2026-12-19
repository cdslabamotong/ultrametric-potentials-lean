import PolygonPatterns

/-!
# Translating the root and removing the unused tail of a placement
Translation preserves *all* material distances, including at a collapse.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Present
open Finset Collapse Vary Perturb Topology Filter
open scoped Classical
variable {n l i j k r : ℕ} {K L : Faces} {p q : Config} {b cap w : Moments.Table}

variable {T : Pattern n}

/-- Exactly the weak orientation condition on the cyclically ordered triangles. -/
def Oriented (K : Faces) (p : Config) : Prop :=
  ∀ i j k : ℕ, i < j → j < k → {i,j,k} ∈ K → 0 ≤ area (p i) (p j) (p k)

def StrictFaces (K : Faces) (p : Config) : Prop :=
  ∀ i j k : ℕ, i < j → j < k → {i,j,k} ∈ K → 0 < area (p i) (p j) (p k)

theorem StrictFaces.weak (h : StrictFaces K p) : Oriented K p :=
  fun i j k ij jk m => (h i j k ij jk m).le

def Admissible (T : Pattern n) (b cap : Moments.Table) (p : Config) : Prop :=
  Oriented T.faces p ∧ Within n b cap (cornerDist T.faces n p)

/-- A finite placement represented in the shared function type ℕ → Plane. -/
def Normal (n : ℕ) (p : Config) := p 0 = 0 ∧ ∀ i, n < i → p i = 0

def normalize (n : ℕ) (p : Config) (i : ℕ) : Plane :=
  if i ≤ n then p i - p 0 else 0

theorem normal_normalize (n : ℕ) (p : Config) : Normal n (normalize n p) :=
  ⟨by simp [normalize],fun _ h => if_neg (not_le.mpr h)⟩

theorem normalize_eq (h : Normal n p) : normalize n p = p := by
  funext i
  by_cases le : i ≤ n
  · simp [normalize,le,h.1]
  simp [normalize,le,h.2 i (lt_of_not_ge le)]

theorem area_normalize (hi : i ≤ n) (hj : j ≤ n) (hk : k ≤ n) (p : Config) :
    area (normalize n p i) (normalize n p j) (normalize n p k) = area (p i) (p j) (p k) := by
  simp only [normalize,if_pos hi,if_pos hj,if_pos hk,area,Tight.orient,Prod.fst_sub,Prod.snd_sub,
    sub_sub_sub_cancel_right]

theorem oriented_normalize (T : Pattern n) (h : Oriented T.faces p) :
    Oriented T.faces (normalize n p) := by
  intro i j k ij jk m
  have hk : k ≤ n := mem_vertices.mp (T.face_bound m (by simp))
  rw [area_normalize (by omega) (by omega) hk]
  exact h _ _ _ ij jk m

theorem position_normalize {x : Node} (h : Probability n x) (p : Config) :
    position (normalize n p) n x = position p n x - p 0 := by
  have f (g : Plane → ℝ) (sub : ∀ a b, g (a-b) = g a - g b) :
      (∑ i ∈ vertices n, x i * g (normalize n p i)) =
        (∑ i ∈ vertices n, x i * g (p i)) - g (p 0) := by
    calc
      _ = ∑ i ∈ vertices n, (x i * g (p i) - x i * g (p 0)) := by
        apply sum_congr rfl
        intro i hi
        rw [normalize,if_pos (mem_vertices.mp hi),sub,mul_sub]
      _ = _ := by rw [sum_sub_distrib,← sum_mul,h.2,one_mul]
  exact Prod.ext (f Prod.fst (by intros; rfl)) (f Prod.snd (by intros; rfl))

theorem path_congr {X : Type*} {F : Finset (Set X)} {D E : X → Plane} {a c : X} {s : ℝ}
    (eq : ∀ W ∈ F, ∀ x ∈ W, ∀ y ∈ W, length (D x) (D y) = length (E x) (E y))
    (h : Vary.Path F D a c s) : Vary.Path F E a c s := by
  induction h with
  | start => exact .start
  | step _ hw hx hy ih =>
    rw [eq _ hw _ hx _ hy]
    exact ih.step hw hx hy

theorem travel_normalize (T : Pattern n) (p : Config) (x y : Node) :
    travel (cells T.faces) (position (normalize n p) n) x y =
      travel (cells T.faces) (position p n) x y := by
  have eq (W) (hw : W ∈ cells T.faces) (a) (ha : a ∈ W) (c) (hc : c ∈ W) :
      length (position (normalize n p) n a) (position (normalize n p) n c) =
      length (position p n a) (position p n c) := by
    rw [position_normalize (x:=a) (T.boundary.weights W hw a ha),
        position_normalize (x:=c) (T.boundary.weights W hw c hc)]
    simp only [length,distSq,Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right]
  unfold travel
  congr 1
  ext s
  exact ⟨path_congr eq,path_congr (fun W m a h c g => (eq W m a h c g).symm)⟩

theorem corner_normalize (T : Pattern n) (p : Config) :
    cornerDist T.faces n (normalize n p) = cornerDist T.faces n p :=
  funext fun _ => funext fun _ => travel_normalize T p _ _

theorem Admissible.normalized (h : Admissible T b cap p) :
    Admissible T b cap (normalize n p) :=
  ⟨oriented_normalize T h.1,by rw [corner_normalize]; exact h.2⟩

end UltrametricPotentials.Moments.Present
