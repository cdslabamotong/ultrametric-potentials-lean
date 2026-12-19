import SplitDiagonal
import BendPentagon
/-! Checks at the smallest size, wraparound after insertion, and coincident developments. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j k l m r a b : ℕ} {M : Model n} {H : Pattern n} {p : Config}
  {A B C : Arm (Fin (n+1))} {L R : Faces} {I J : Finset ℕ}

namespace SplitCheck

theorem excludes_sides (H : Pattern n) (i : ℕ) :
    ¬ InnerEdge H i (i+1) ∧ ¬ InnerEdge H 0 n := by
  constructor
  · exact fun e => (lt_irrefl _) e.gap
  intro e
  rcases e.off with h|h <;> exact lt_irrefl _ h

def four : Model 3 where
  pattern := fanPattern (by decide)
  p := Pentagon.p
  pos := by
    intro a b c ab bc h
    apply Pentagon.disk.pos a b c ab bc
    obtain ⟨k,t,e⟩ := mem_image.mp (show _ ∈ fanFaces 3 from h)
    exact mem_image.mpr ⟨k,mem_Ico.mpr
      ⟨(mem_Ico.mp t).1,lt_trans (mem_Ico.mp t).2 (by decide : 3 < 4)⟩,e⟩

theorem two_triangles : ∃ d : Division four 0 2,
    d.first.faces = {{0,1,2}} ∧ d.second.faces = {{0,1,2}} := by
  have link : Link four.pattern.faces 0 2 :=
    ⟨by decide,fanFace 1,mem_image_of_mem fanFace (by decide : 1 ∈ Ico 1 3),
     by decide,by decide⟩
  obtain ⟨d⟩ := task_C1 (M:=four) (by decide) (by decide) (by decide) link
  have single (T : Pattern 2) : T.faces = {{0,1,2}} := by
    ext F
    rw [mem_singleton]
    constructor
    · intro h
      obtain ⟨a,b,c,_,ab,bc,cn,rfl⟩ := T.split.face h
      rw [show a=0 by omega,show b=1 by omega,show c=2 by omega]
    intro e
    obtain ⟨b,u,v,m⟩ := base_face T.split T.size
    rw [e,← show b=1 by omega]
    exact m
  exact ⟨d,single d.first,single d.second⟩

theorem pentagon_split :
    ¬ Link Pentagon.disk.pattern.faces 1 4 ∧
    ∃ H : Pattern 4, ∃ g : Insertion Pentagon.disk 1 4 H,
      Nonempty (Division g.result 1 4) := by
  obtain ⟨H,g⟩ := Pentagon.inserted
  exact ⟨Pentagon.missing.absent,H,g,g.divide (by decide) le_rfl (by decide)⟩

theorem pentagon_perimeters :
    perimeter (Fin.val ∘ visit 4 1) 3 = [(1,2),(2,3),(3,4),(4,1)] ∧
    perimeter (Fin.val ∘ visit 4 4) 2 = [(4,0),(0,1),(1,4)] := by decide

/-- The first and last fan triangles have exactly the same developed image.
They lie on opposite sides of 0--3 in the material disk. -/
theorem overlap_split : ∃ d : Division Overlap.disk 0 3,
    fanFace 1 ∈ onArc 6 0 d.first.faces ∧ fanFace 5 ∈ onArc 6 3 d.second.faces ∧
    Overlap.disk.dev '' Overlap.disk.tile (fanFace 1) =
      Overlap.disk.dev '' Overlap.disk.tile (fanFace 5) ∧
    Set.range d.left.embed ∩ Set.range d.right.embed = Overlap.disk.tile {0,3} := by
  have link : Link Overlap.disk.pattern.faces 0 3 :=
    ⟨by decide,fanFace 2,mem_image_of_mem fanFace (by decide : 2 ∈ Ico 1 6),
     by decide,by decide⟩
  obtain ⟨d⟩ := task_C1 (M:=Overlap.disk) (by decide) (by decide) (by decide) link
  refine ⟨d,?_,?_,Overlap.same_image.2.2.2,d.regions.2.2.2⟩
  · have h : fanFace 1 ∈ Overlap.disk.pattern.faces :=
      mem_image_of_mem fanFace (by decide : 1 ∈ Ico 1 6)
    rw [← d.partition.1] at h
    rcases mem_union.mp h with u|v
    · exact u
    have bad := return_limits (i:=0) (j:=3) (n:=6) (Q:=d.second)
      (by decide) (by decide) v (by decide : 1 ∈ fanFace 1)
    omega
  have h : fanFace 5 ∈ Overlap.disk.pattern.faces :=
    mem_image_of_mem fanFace (by decide : 5 ∈ Ico 1 6)
  rw [← d.partition.1] at h
  rcases mem_union.mp h with u|v
  · have bad := arc_limits (i:=0) (j:=3) (n:=6) (P:=d.first)
      (by decide) (by decide) u (by decide : 5 ∈ fanFace 5)
    omega
  exact v

end SplitCheck

end UltrametricPotentials.Moments.Flip
