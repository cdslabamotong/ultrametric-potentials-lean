import Wolenski
/-! Concrete checks of the geometric input and of a degenerate target. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Wolenski.Examples
open Set
open scoped Classical

def marks : Finset Plane := {(0,0),(0,1),(1,0),(1,1)}
def horiz (v : ℝ) : Edge := ((0,v),(1,v))
def vert (u : ℝ) : Edge := ((u,0),(u,1))
def sides : Finset Edge := {horiz 0,horiz 1,vert 0,vert 1}

theorem on_horiz (x y t : ℝ) : (x,y) ∈ edge (horiz t) ↔ x ∈ I ∧ y = t := by
  rw [edge,EligibleGraph.mem_segment_iff]
  constructor
  · rintro ⟨u,m,e⟩
    have eq : (u,t) = (x,y) := by
      rw [← e]; apply Prod.ext <;> simp [horiz,interpolate]; ring
    cases eq; exact ⟨m,rfl⟩
  rintro ⟨m,rfl⟩
  exact ⟨x,m,by apply Prod.ext <;> simp [horiz,interpolate]; ring⟩

theorem on_vert (x y t : ℝ) : (x,y) ∈ edge (vert t) ↔ x = t ∧ y ∈ I := by
  rw [edge,EligibleGraph.mem_segment_iff]
  constructor
  · rintro ⟨u,m,e⟩
    have eq : (t,u) = (x,y) := by
      rw [← e]; apply Prod.ext <;> simp [vert,interpolate]; ring
    cases eq; exact ⟨rfl,m⟩
  rintro ⟨rfl,m⟩
  exact ⟨y,m,by apply Prod.ext <;> simp [vert,interpolate]; ring⟩

theorem unit_square : Polygon square marks := by
  refine ⟨⟨Homeomorph.refl _⟩,?_,sides,?_,?_⟩
  · intro x m
    simp only [marks,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl <;> simp only [square,I,mem_prod,mem_Icc] <;> norm_num
  · rintro ⟨x,y⟩ h
    simp only [square,I,frontier_prod_eq,frontier_Icc zero_le_one,isClosed_Icc.closure_eq,
      mem_union,mem_prod,mem_insert_iff,mem_singleton_iff] at h
    rcases h with ⟨m,rfl|rfl⟩|⟨rfl|rfl,m⟩
    · exact ⟨horiz 0,by simp [sides],(on_horiz _ _ _).mpr ⟨m,rfl⟩⟩
    · exact ⟨horiz 1,by simp [sides],(on_horiz _ _ _).mpr ⟨m,rfl⟩⟩
    · exact ⟨vert 0,by simp [sides],(on_vert _ _ _).mpr ⟨rfl,m⟩⟩
    exact ⟨vert 1,by simp [sides],(on_vert _ _ _).mpr ⟨rfl,m⟩⟩
  rintro e he f hf ne ⟨x,y⟩ ⟨a,b⟩
  simp only [sides,Finset.mem_insert,Finset.mem_singleton] at he hf
  rcases he with rfl|rfl|rfl|rfl <;> rcases hf with rfl|rfl|rfl|rfl
  all_goals try exact (ne rfl).elim
  all_goals
    simp only [on_horiz,on_vert] at a b
    simp only [marks,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    rcases a with ⟨a1,a2⟩
    rcases b with ⟨b1,b2⟩
    subst_vars
    simp_all only [zero_ne_one,one_ne_zero,not_false_eq_true,or_true,true_or,and_self]

/-- A genuine three-arm tree. -/
theorem tripod : Target (segment ℝ (-1,0) (1,0) ∪ segment ℝ (0,0) (0,1)) := by
  apply Target.attach (.interval _ _) (.interval _ _) (0,0)
  ext p
  constructor
  · rintro ⟨h,g⟩
    obtain ⟨s,_,es⟩ := EligibleGraph.mem_segment_iff.mp h
    obtain ⟨t,_,et⟩ := EligibleGraph.mem_segment_iff.mp g
    apply mem_singleton_iff.mpr
    exact Prod.ext (by rw [← et]; simp [interpolate]) (by rw [← es]; simp [interpolate])
  rintro rfl
  exact ⟨EligibleGraph.mem_segment_iff.mpr ⟨1/2,by constructor <;> norm_num,
    by norm_num [interpolate]⟩,left_mem_segment _ _ _⟩
end UltrametricPotentials.Wolenski.Examples
