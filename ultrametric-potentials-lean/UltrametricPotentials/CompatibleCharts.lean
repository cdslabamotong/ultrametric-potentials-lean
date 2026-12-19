import TriangleCharts
import RoutePartition
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Vary
open Intrinsic Perturb Filter Topology Finset
open scoped Classical
variable {X : Type*} [MetricSpace X] {n i j : ℕ}
  {D E U : X → Plane} {C : Finset X} {F : Finset (Set X)} {v : ℕ → X}
  {T : Triangulation (D ∘ v) n} {a b c : X} {s r : ℝ}

variable {W L : Set X} {k l m r' : ℕ}

theorem charts_equal (M : Indexed D C F v T)
    (hw : W ∈ F) (hl : L ∈ F) (ne : W ≠ L) (x : X) (hx : x ∈ W ∩ L)
    (A : Triangle D v n W i j k) (B : Triangle D v n L l m r') :
    chart (D ∘ v) i j k (D x) = chart (D ∘ v) l m r' (D x) := by
  obtain ⟨a,ha,b,hb,ya,yb,eq⟩ := M.common W hw L hl ne x hx
  obtain ⟨u,hu,rfl⟩ := (M.marks _).mp ha
  obtain ⟨w,hv,rfl⟩ := (M.marks _).mp hb
  let G := (M.disk.mesh.tree.piece M.disk.cell).toCAT
  have dev := M.disk.mesh.charts.development G
  have line := (M.disk.cell W hw).1 _ ya.1 _ yb.1
  obtain ⟨t,ht,same⟩ := on_geodesic G eq
  have ep : D x = point (D (v u)) (D (v w)) t := by
    rw [← same]; exact developed_segment dev G line ht
  funext z
  rw [ep,chart_affine,chart_affine,A.vertex u hu ya.1,A.vertex w hv yb.1,
    B.vertex u hu ya.2,B.vertex w hv yb.2]

/-- The development sends every corner to the stated placement and
interpolates linearly on all segments of each closed face. -/
def Placement (D : X → Plane) (v : ℕ → X) (n : ℕ) (F : Finset (Set X))
    (p : Config) (E : X → Plane) : Prop :=
  (∀ i ≤ n, E (v i) = p i) ∧
    ∀ W ∈ F, ∀ a ∈ W, ∀ b ∈ W, ∀ x ∈ W, ∀ t ∈ Set.Icc (0:ℝ) 1,
      D x = point (D a) (D b) t → E x = point (E a) (E b) t

theorem place_sum (p : Config) (n : ℕ) (u w z : Node) (t : ℝ)
    (h : ∀ l, z l = (1-t)*u l + t*w l) :
    position p n z = point (position p n u) (position p n w) t := by
  apply Prod.ext <;> simp only [position,point,lin,h,add_mul,mul_assoc,sum_add_distrib,← mul_sum]

theorem coordinates_exist (M : Indexed D C F v T) (faces : Triangular D v n F) :
    ∃ B : Coordinates D v n, ∀ p, Placement D v n F p (B.warp p) := by
  unfold Triangular at faces
  choose! I J K face using faces
  have cover (x : X) := M.disk.mesh.tree.cover x (Set.mem_univ x)
  choose W mem inside using cover
  let z := fun x => chart (D ∘ v) (I (W x)) (J (W x)) (K (W x)) (D x)
  have agree (L : Set X) (hl : L ∈ F) (x) (hx : x ∈ L) :
      z x = chart (D ∘ v) (I L) (J L) (K L) (D x) := by
    by_cases eq : W x = L
    · simp only [z,eq]
    exact charts_equal M (mem x) hl eq x ⟨inside x,hx⟩ (face _ (mem x)) (face L hl)
  let B : Coordinates D v n :=
    { weights := z
      mark := fun i hi => (face _ (mem (v i))).vertex i hi (inside _)
      nonneg := fun x l _ => ((face _ (mem x)).evaluate (inside x)).1 l
      unit := fun x => ((face _ (mem x)).evaluate (inside x)).2.1
      develop := fun x => ((face _ (mem x)).evaluate (inside x)).2.2 }
  refine ⟨B,fun p => ⟨fun _ hi => B.vertex p hi,?_⟩⟩
  intro L hl a ha b hb x hx t _ e
  apply place_sum
  intro l
  change z x l = (1-t)*z a l + t*z b l
  rw [agree L hl x hx,agree L hl a ha,agree L hl b hb,e,chart_affine]

end UltrametricPotentials.Moments.Vary
