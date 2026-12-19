import InsertVisible
/-! Exact check with two crossings tied for maximum height. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip.Pentagon
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical

def p : Config
  | 0 => (0,-1)
  | 1 => (2,0)
  | 2 => (1,1)
  | 3 => (-1,1)
  | _ => (-2,0)

theorem convex : PositivePolygon p 4 := by
  refine ⟨by decide,?_⟩
  intro a ha b hb adj c hc ca cb
  have sides : (a=0 ∧ b=1) ∨ (a=1 ∧ b=2) ∨ (a=2 ∧ b=3) ∨ (a=3 ∧ b=4) ∨
      (a=4 ∧ b=0) := by omega
  have corner : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 := by omega
  rcases sides with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases corner with rfl|rfl|rfl|rfl|rfl <;>
    first | solve | omega
          | norm_num [area,Tight.orient,p]

def disk : Model 4 := ⟨fanPattern (by decide),p,fan_strict convex.is_fan⟩

theorem straight : Straight disk.dev (disk.mark 1) (disk.mark 4) := by
  rw [Straight,disk.dev_mark (by decide : 1 ≤ 4),disk.dev_mark le_rfl,
    disk.dist_mark (by decide : 1 ≤ 4) le_rfl]
  change distSq (p 1) (p 4) = cornerDist (fanFaces 4) 4 p 1 4 ^ 2
  rw [fan_distance_eq,convex.fan_squared (by decide : 1 ≤ 4) le_rfl]

theorem missing : Missing disk 1 4 := by
  apply missing_of_clear (by decide) le_rfl
  · intro z hz bt
    obtain ⟨k,hk,rfl⟩ := disk.mem_marks.mp hz
    obtain ⟨t,ht,e⟩ := bt.param disk.cat
    have eq := developed_segment (disk.charts.development disk.cat) disk.cat straight
      (Set.Ioo_subset_Icc_self ht)
    rw [e,disk.dev_mark hk,disk.dev_mark (by decide : 1 ≤ 4),disk.dev_mark le_rfl] at eq
    have l : k ≠ 1 := fun e => bt.1 (congrArg disk.mark e)
    have r : k ≠ 4 := fun e => bt.2.1 (congrArg disk.mark e)
    have y : (p k).2 = (lin (1-t) t (p 1) (p 4)).2 := congrArg Prod.snd eq
    rcases (show k=0 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl <;> norm_num [p,lin] at y
  rintro ⟨_,A,m,a,b⟩
  change A ∈ fanFaces 4 at m
  obtain ⟨k,_,rfl⟩ := mem_image.mp m
  simp only [fanFace,mem_insert,mem_singleton] at a b
  omega

def tile (k : ℕ) := disk.tile (fanFace k)

theorem where_face {U : Set disk.Space} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (m : U ∈ disk.faces) (x : traceAt disk 1 4 t ∈ U) :
    (U = tile 1 ∧ t ≤ 3/8) ∨ (U = tile 2 ∧ 3/8 ≤ t ∧ t ≤ 5/8) ∨
      (U = tile 3 ∧ 5/8 ≤ t) := by
  obtain ⟨F,g,rfl⟩ := disk.mem_faces.mp m
  obtain ⟨k,hk,rfl⟩ := mem_image.mp (show F ∈ fanFaces 4 from g)
  have mem : point (p 1) (p 4) t ∈ tri (p 0) (p k) (p (k+1)) := by
    change point (disk.p 1) (disk.p 4) t ∈ tri (disk.p 0) (disk.p k) (disk.p (k+1))
    rw [← missing.develop ht,← tile_image disk g]
    exact ⟨_,x,rfl⟩
  obtain ⟨lo,hi⟩ := mem_Ico.mp hk
  have signs := (tri_test (convex.is_fan.2 k lo hi)).mp mem
  rcases (show k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl
  · left; refine ⟨rfl,?_⟩
    norm_num [p,area,Tight.orient,point,lin] at signs; linarith
  · right; left; refine ⟨rfl,?_⟩
    norm_num [p,area,Tight.orient,point,lin] at signs; constructor <;> linarith
  right; right; refine ⟨rfl,?_⟩
  norm_num [p,area,Tight.orient,point,lin] at signs; linarith

theorem only_times {t : ℝ} (h : CrossAt disk 1 4 t) : t = 3/8 ∨ t = 5/8 := by
  obtain ⟨ht,U,m,V,k,ne,x⟩ := h
  have unit := Set.Ioo_subset_Icc_self ht
  rcases where_face unit m x.1 with ⟨rfl,_⟩|⟨rfl,_,_⟩|⟨rfl,_⟩ <;>
    rcases where_face unit k x.2 with ⟨rfl,_⟩|⟨rfl,_,_⟩|⟨rfl,_⟩ <;>
      first | exact (ne rfl).elim
            | solve | left; linarith
            | solve | right; linarith

theorem gaps : Gap disk 1 4 0 (3/8) ∧ Gap disk 1 4 (3/8) (5/8) ∧ Gap disk 1 4 (5/8) 1 := by
  refine ⟨⟨le_rfl,by norm_num,by norm_num,?_⟩,⟨by norm_num,by norm_num,by norm_num,?_⟩,
    by norm_num,by norm_num,le_rfl,?_⟩
  all_goals
    rintro t ⟨l,r⟩ h
    rcases only_times h with e|e <;> linarith

theorem middle : ∀ r ∈ Set.Icc (3/8:ℝ) (5/8), traceAt disk 1 4 r ∈ tile 2 := by
  obtain ⟨U,m,sub⟩ := gaps.2.1.one_tile
  rcases where_face (t:=1/2) (by constructor <;> norm_num) m
      (sub _ (by constructor <;> norm_num)) with ⟨_,h⟩|⟨rfl,_⟩|⟨_,h⟩
  · norm_num at h
  · exact sub
  norm_num at h

theorem plateau {t : ℝ} (ht : t ∈ Set.Icc (3/8:ℝ) (5/8)) : profile disk 1 4 t = 4 := by
  have m : ({0,2,3} : Finset ℕ) ∈ disk.pattern.faces :=
    mem_image_of_mem fanFace (by decide : 2 ∈ Ico 1 4)
  have pos : 0 < area (disk.p 0) (disk.p 2) (disk.p 3) :=
    convex.is_fan.2 2 (by decide) (by decide)
  rw [missing.affine_on m pos (Set.Icc_subset_Icc (by norm_num) (by norm_num) ht) (middle _ ht)]
  change interp (height (p 1) (p 4)) (p 0) (p 2) (p 3) (point (p 1) (p 4) t) = 4
  norm_num [interp,height,p,area,Tight.orient,point,lin]
  ring

theorem crossings (t : ℝ) : CrossAt disk 1 4 t ↔ t = 3/8 ∨ t = 5/8 := by
  have m : tile 2 ∈ disk.faces :=
    disk.tile_mem (mem_image_of_mem fanFace (by decide : 2 ∈ Ico 1 4))
  refine ⟨only_times,?_⟩
  rintro (rfl|rfl)
  · obtain ⟨U,k,z⟩ := gaps.1.one_tile
    refine ⟨⟨by norm_num,by norm_num⟩,U,k,tile 2,m,?_,
      z _ ⟨by norm_num,le_rfl⟩,middle _ ⟨le_rfl,by norm_num⟩⟩
    intro e
    have y := z 0 ⟨le_rfl,by norm_num⟩
    rw [e,traceAt,disk.cat.start,tile,disk.mark_tile (by decide : 1 ≤ 4)] at y
    exact (by decide : 1 ∉ fanFace 2) y
  obtain ⟨U,k,z⟩ := gaps.2.2.one_tile
  refine ⟨⟨by norm_num,by norm_num⟩,U,k,tile 2,m,?_,
    z _ ⟨le_rfl,by norm_num⟩,middle _ ⟨by norm_num,le_rfl⟩⟩
  intro e
  have y := z 1 ⟨by norm_num,le_rfl⟩
  rw [e,traceAt,disk.cat.stop,tile,disk.mark_tile le_rfl] at y
  exact (by decide : 4 ∉ fanFace 2) y

theorem first_bend : ∃ a b c d, BendAt disk 1 4 a b c d 0 (3/8) (5/8) := by
  apply missing.bend_at_peak gaps.1 gaps.2.1
  · rw [missing.at_ends.1,plateau ⟨le_rfl,by norm_num⟩]
    norm_num
  rw [plateau ⟨by norm_num,le_rfl⟩,plateau ⟨le_rfl,by norm_num⟩]

theorem inserted : ∃ H : Pattern 4, Insertion disk 1 4 H :=
  insert_visible missing.ij missing.jn missing.visible

end UltrametricPotentials.Moments.Flip.Pentagon
