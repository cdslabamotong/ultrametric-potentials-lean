import TreeCorrespondence

/-! The disk is intrinsic. Its development is an isometry on each
individual triangle. Distinct occurrences can develop to the same site. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Assembly
open Delaunay Dual Finset
open scoped Classical
variable {n : ℕ} {p : Sites n} {b : Table n} {F : Finset (Set (Fin n))}
  {A B C X Y : Face F} {i j k x y : Fin n} {U W Z : Finset (Face F)}
open Moments.Reduce Moments.Flip Moments.Collapse Moments.Present
variable {L R P : Arm (Fin n)}
variable {ι : ℕ → Fin n} {l m r s t N : ℕ} {K H : Faces} {I J : Finset ℕ} {T : Pattern N}
open Moments.Perturb Moments.Vary Moments.Realize

def Sheet.model (h : Sheet p b U T ι) : Model N :=
  ⟨T,p ∘ ι,h.positive⟩

theorem Sheet.separate (h : Sheet p b U T ι) (hs : s ≤ N) (ht : t ≤ N) (ne : s ≠ t) :
    h.model.mark s ≠ h.model.mark t :=
  fun e => ne (h.model.distinct hs ht e)

theorem Sheet.develop (h : Sheet p b U T ι) (a : I ∈ T.faces) (lab : I.image ι = sites A) :
    position (p ∘ ι) N '' simplex I = cell p A.val := by
  obtain ⟨x,y,z,_,d,f,rn,rfl⟩ := T.split.face a
  have pos : 0 < Moments.area (p (ι x)) (p (ι y)) (p (ι z)) := h.positive x y z d f a
  rw [triangle_image d f rn,labels lab,cell_triangle pos]
  rfl

theorem site_length (x y : Plane) : length x y = euclidean x y := by
  unfold length
  rw [← (euclidean_spec x y).2,Real.sqrt_sq (euclidean_spec x y).1]

theorem corner_lower (T : Pattern N) (ι : ℕ → Fin n) (hb : IsBottleneck p b)
    (hs : s ≤ N) (ht : t ≤ N) :
    b (ι s) (ι t) ≤ cornerDist T.faces N (p ∘ ι) s t := by
  have conn := T.boundary.join (T.boundary.corner_in hs) (T.boundary.corner_in ht)
  apply le_csInf (conn (position (p ∘ ι) N))
  intro r m
  have e := Moments.Vary.Path.lower (show Moments.Vary.Path (cells T.faces)
    (position (p ∘ ι) N) (corner s) (corner t) r from m)
  rw [position_corner _ hs,position_corner _ ht] at e
  apply le_trans _ e
  have d := Real.sqrt_le_sqrt (hb.direct (ι s) (ι t))
  rw [Real.sqrt_sq (hb.nonneg _ _)] at d
  exact d

theorem Sheet.eligible_rim (h : Sheet p b U T ι) (hb : IsBottleneck p b)
    (u : Triangulates p F) (m : A ∈ U) (v : OnLeft p A.val i j) (e : Eligible p b i j) :
    ∃ I s t, I ∈ T.faces ∧ I.image ι = sites A ∧ Port I s t ∧ ι s = i ∧ ι t = j ∧
      RimSide N s t ∧ cornerDist T.faces N (p ∘ ι) s t = b i j := by
  obtain ⟨I,s,t,a,lab,w,rfl,rfl⟩ := h.lift_side u m v
  have r := (h.rim_iff hb ⟨I,a,w⟩).mpr (.inl e)
  refine ⟨I,s,t,a,lab,w,rfl,rfl,r,?_⟩
  rw [rim_distance T _ r,site_length]
  exact ((eligible_iff_length hb).mp e).2

end UltrametricPotentials.Assembly
