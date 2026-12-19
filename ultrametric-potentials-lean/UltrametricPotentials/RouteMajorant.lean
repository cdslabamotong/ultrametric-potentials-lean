import StraightVariation
import RoutePartition
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Vary
open Intrinsic Perturb Filter Topology Finset
open scoped Classical
variable {X : Type*} [MetricSpace X] {n i j : ℕ}
  {D E U : X → Plane} {C : Finset X} {F : Finset (Set X)} {v : ℕ → X}
  {T : Triangulation (D ∘ v) n} {a b c : X} {s r : ℝ}

variable {Q : ℝ → X → Plane}

def pieceRate (D U : X → Plane) (C : Finset X) (v : ℕ → X) (a b : X) (e : ℕ × ℕ) :=
  if RoutePiece C a b (v e.1) (v e.2) then slope D U (v e.1) (v e.2) else 0

def routeRate (D U : X → Plane) (C : Finset X) (v : ℕ → X) (n : ℕ) (a b : X) :=
  ∑ e ∈ pairs n, pieceRate D U C v a b e

theorem route_cut (G : CAT X) (hc : c ∈ C) (h : Between a c b) :
    routeRate D U C v n a b = routeRate D U C v n a c + routeRate D U C v n c b := by
  unfold routeRate
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  unfold pieceRate
  rw [routed_iff G hc h]
  split_ifs with p l r
  · exact (routed_disjoint h l r).elim
  all_goals simp_all

theorem route_single (M : Indexed D C F v T) (ij : i < j) (jn : j ≤ n)
    (h : Clear C (v i) (v j)) : routeRate D U C v n (v i) (v j) = slope D U (v i) (v j) := by
  have hi := ij.le.trans jn
  have ne : v i ≠ v j := fun eq => ij.ne (M.distinct _ hi _ jn eq)
  unfold routeRate
  rw [sum_eq_single_of_mem (i,j) (mem_pairs.mpr ⟨ij,jn⟩)]
  · exact if_pos (show RoutePiece C (v i) (v j) (v i) (v j) from ⟨h,ne,.inl (by simp)⟩)
  intro e he other
  obtain ⟨lt,le⟩ := mem_pairs.mp he
  have x := (M.marks _).mpr ⟨e.1,lt.le.trans le,rfl⟩
  have y := (M.marks _).mpr ⟨e.2,le,rfl⟩
  apply if_neg
  rintro ⟨_,k,eq|eq⟩
  · obtain ⟨l,r⟩ := h.identify x y k eq
    exact other (Prod.ext (M.distinct _ (lt.le.trans le) _ hi l) (M.distinct _ le _ jn r))
  · obtain ⟨l,r⟩ := h.identify y x k.symm eq
    have l' := M.distinct _ le _ hi l
    have r' := M.distinct _ (lt.le.trans le) _ jn r
    omega

theorem route_swap (D U : X → Plane) (C : Finset X) (v : ℕ → X) (n : ℕ) (a b : X) :
    routeRate D U C v n b a = routeRate D U C v n a b := by
  apply sum_congr rfl
  intro e _
  have swap (x y : X) : RoutePiece C b a x y ↔ RoutePiece C a b x y := by
    unfold RoutePiece
    rw [dist_comm b a,dist_comm b x,dist_comm b y,dist_comm x a,dist_comm y a,dist_comm y x]
    constructor <;> rintro ⟨h,k,r|r⟩
    all_goals exact ⟨h,k,by first | left; linarith only [r] | right; linarith only [r]⟩
  simp only [pieceRate,swap]

theorem route_clear (M : Indexed D C F v T) (ha : a ∈ C) (hb : b ∈ C)
    (ne : a ≠ b) (h : Clear C a b) : routeRate D U C v n a b = slope D U a b := by
  obtain ⟨i,hi,rfl⟩ := (M.marks a).mp ha
  obtain ⟨j,hj,rfl⟩ := (M.marks b).mp hb
  rcases lt_or_gt_of_ne (show i ≠ j from fun e => ne (congrArg v e)) with lt|gt
  · exact route_single M lt hj h
  · rw [route_swap,route_single M gt hi h.symm,slope,slope,ds_swap,dist_comm]

theorem route_major {a b : X} (M : Indexed D C F v T)
    (motion : ∀ x, Vel (fun t => Q t x) (D x) (U x))
    (ha : a ∈ C) (hb : b ∈ C) (ne : a ≠ b) :
    Major F Q a b (routeRate D U C v n a b) := by
  let G := (M.disk.mesh.tree.piece M.disk.cell).toCAT
  by_cases h : Clear C a b
  · rw [route_clear M ha hb ne h]
    exact straight_major M motion (h.straight (M.disk.mesh.charts.development G))
  unfold Clear at h
  push_neg at h
  obtain ⟨c,hc,cut⟩ := h
  rw [route_cut G hc cut]
  exact Major.join cut.2.2 (route_major M motion ha hc cut.1.symm)
    (route_major M motion hc hb cut.2.1)
termination_by (interior C a b).card
decreasing_by
  · exact cut_smaller hc cut
  · rw [interior_symm C c b,interior_symm C a b]
    exact cut_smaller hc ⟨cut.2.1,cut.1,
      by rw [dist_comm b a,cut.2.2,dist_comm b c,dist_comm c a,add_comm]⟩

end UltrametricPotentials.Moments.Vary
