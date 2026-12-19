import TreeAssembly
import DualChecks

/-! A genuine retained seam, a singleton case and a separate test of
the metric quotient for a disk with repeated site labels. -/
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
open EligibleExamples Moments.Realize

theorem singleton_disk (h : Sheet p b {A} T ι) : N = 2 ∧ T.faces.card = 1 := by
  obtain ⟨P,c,_⟩ := h.numbering
  have size : N = 2 := by simpa using h.size
  have v := c.size
  rw [numbered_size c]
  exact ⟨size,by omega⟩

theorem square_seam {b : Table 4} (hb : IsBottleneck square b) :
    ∃ F, Triangulates square F ∧ Retains F square b ∧
      ∃ (D : (retained square b F).ConnectedComponent)
        (N : ℕ) (T : Pattern N) (ι : ℕ → Fin 4), Sheet square b D.supp.toFinset T ι ∧
        ∃ I J s t, I ∈ T.faces ∧ J ∈ T.faces ∧ I ≠ J ∧ Port I s t ∧ Port J t s ∧
          ¬ RimSide N s t ∧ ¬ Eligible square b (ι s) (ι t) := by
  obtain ⟨F,u,keep,_,A,B,adj,_⟩ := square_bridge hb
  let D := (retained square b F).connectedComponentMk A
  have m : A ∈ D.supp.toFinset := Set.mem_toFinset.mpr ((D.mem_supp_iff A).mpr rfl)
  obtain ⟨N,T,ι,h⟩ := task_E4 square_inj hb u keep D
  obtain ⟨i,j,e⟩ := adj
  have v : Across square b A i j B := e
  obtain ⟨I,J,s,t,a,d,la,lb,w,q,rfl,rfl⟩ := h.glue hb u m v
  refine ⟨F,u,keep,D,N,T,ι,h,I,J,s,t,a,d,?_,w,q,
    no_reverse_rim (T:=T) ⟨J,d,q⟩,v.2.2.1⟩
  intro eq
  subst J
  exact v.adj.ne (sites_injective F (la.symm.trans lb))

/-- A three-triangle fan slit along one radius. This fixture tests
numbering and realization independently of which edges are eligible. -/
def slit : Pattern 4 :=
  ⟨_,by decide,.cut (k:=3) (by decide) (by decide)
    (.cut (k:=2) (by decide) (by decide)
      (.cut (k:=1) (by decide) (by decide) (.side 0) (.side 1)) (.side 2)) (.side 3)⟩

def repeatSite (i : ℕ) : Fin 4 := if i = 4 then 1 else ⟨i%4,by omega⟩

theorem slit_positive : StrictFaces slit.faces (hub ∘ repeatSite) := by
  intro i j k d f m
  simp [slit] at m
  rcases m with a|a|a
  · obtain ⟨rfl,rfl,rfl⟩ := sorted_eq (by decide) (by decide) d f a
    norm_num [repeatSite,hub,Moments.area,Tight.orient]
  · obtain ⟨rfl,rfl,rfl⟩ := sorted_eq (by decide) (by decide) d f a
    norm_num [repeatSite,hub,Moments.area,Tight.orient]
  obtain ⟨rfl,rfl,rfl⟩ := sorted_eq (by decide) (by decide) d f a
  norm_num [repeatSite,hub,Moments.area,Tight.orient]

def slitDisk : Model 4 := ⟨slit,hub ∘ repeatSite,slit_positive⟩

theorem repeated_corner : repeatSite 1 = repeatSite 4 ∧
    slitDisk.dev (slitDisk.mark 1) = slitDisk.dev (slitDisk.mark 4) ∧
    0 < dist (slitDisk.mark 1) (slitDisk.mark 4) := by
  refine ⟨rfl,?_,dist_pos.mpr (fun e => Nat.ne_of_lt (by decide : 1 < 4)
    (slitDisk.distinct (by decide) (by decide) e))⟩
  rw [slitDisk.dev_mark (by decide : 1 ≤ 4),slitDisk.dev_mark (by decide : 4 ≤ 4)]
  rfl

end UltrametricPotentials.Assembly
