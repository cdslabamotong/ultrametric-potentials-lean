import NetRepresentatives
import DiskInduction
/-! Intrinsic version for marks on the positive disk, using the
bottleneck on ALL corners before restricting to the marked subset. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace UltrametricPotentials.Network
open Finset
open scoped Classical
variable {n m : ℕ} {b : Table n} {i j k : Fin n} {r : ℝ}

open Moments Moments.Flip Moments.Reduce Moments.Realize

def chain (d : Table n) (r : ℝ) := Relation.ReflTransGen (fun i j => d i j ≤ r)

def Bottleneck (d b : Table n) :=
  ∀ i j, IsLeast {r : ℝ | 0 ≤ r ∧ chain d r i j} (b i j)

theorem intrinsic_table (d : Table n) (sym : ∀ i j, d i j = d j i)
    (nn : ∀ i j, 0 ≤ d i j) (pos : ∀ i j, i ≠ j → 0 < d i j) :
    ∃ b, Bottleneck d b ∧ PositiveUltra b ∧ ∀ i j, b i j ≤ d i j := by
  let levels := insert 0 ((univ ×ˢ univ : Finset (Fin n × Fin n)).image
    (fun e => d e.1 e.2))
  have elem (i j : Fin n) : d i j ∈ levels :=
    mem_insert_of_mem (mem_image.mpr ⟨(i,j),by simp,rfl⟩)
  have shrink {i j : Fin n} {t : ℝ} (ht : 0 ≤ t) (p : chain d t i j) :
      ∃ s ∈ levels, 0 ≤ s ∧ s ≤ t ∧ chain d s i j := by
    induction p with
    | refl => exact ⟨0,mem_insert_self _ _,le_rfl,ht,.refl⟩
    | @tail u v _ a ih =>
      obtain ⟨s,m,q,h,before⟩ := ih
      refine ⟨max s (d u v),?_,q.trans (le_max_left _ _),max_le h a,?_⟩
      · rcases max_choice s (d u v) with e|e
        · rw [e]; exact m
        rw [e]; exact elem _ _
      have h' : chain d (max s (d u v)) i u :=
        Relation.ReflTransGen.mono (fun _ _ e => e.trans (le_max_left _ _)) before
      exact .tail h' (le_max_right _ _)
  have entry (i j : Fin n) : ∃ x, IsLeast {t : ℝ | 0 ≤ t ∧ chain d t i j} x := by
    let good := levels.filter (fun t => 0 ≤ t ∧ chain d t i j)
    have ne : good.Nonempty := ⟨d i j,mem_filter.mpr ⟨elem i j,nn i j,.single le_rfl⟩⟩
    refine ⟨good.min' ne,(mem_filter.mp (min'_mem good ne)).2,?_⟩
    rintro t ⟨ht,p⟩
    obtain ⟨s,m,z,e,r⟩ := shrink ht p
    exact (min'_le _ s (mem_filter.mpr ⟨m,z,r⟩)).trans e
  choose b hb using entry
  have path (i j) : chain d (b i j) i j := (hb i j).1.2
  have non (i j) : 0 ≤ b i j := (hb i j).1.1
  refine ⟨b,hb,⟨fun i => le_antisymm ((hb i i).2 ⟨le_rfl,.refl⟩) (non i i),
    ?_,?_,?_⟩,fun i j => (hb i j).2 ⟨nn i j,.single le_rfl⟩⟩
  · intro i j ne
    obtain ⟨x,y,hx,hy,a⟩ := EligibleGraph.exit_step (P := fun k => k = i)
      (path i j) rfl (Ne.symm ne)
    exact (pos _ _ (fun e => hy (e.symm.trans hx))).trans_le a
  · have rev (i j) : b i j ≤ b j i := by
      have rs : Symmetric (fun a c => d a c ≤ b j i) :=
        fun _ _ h => (sym _ _).le.trans h
      exact (hb i j).2 ⟨non _ _,Relation.ReflTransGen.symmetric rs (path j i)⟩
    exact fun i j => le_antisymm (rev i j) (rev j i)
  · intro i j k
    have left : chain d (max (b i j) (b j k)) i j :=
      Relation.ReflTransGen.mono (fun _ _ h => h.trans (le_max_left _ _)) (path i j)
    have right : chain d (max (b i j) (b j k)) j k :=
      Relation.ReflTransGen.mono (fun _ _ h => h.trans (le_max_right _ _)) (path j k)
    exact (hb i k).2 ⟨(non _ _).trans (le_max_left _ _),left.trans right⟩

def point (X : Model n) (i : Fin (n+1)) : X.Space := X.mark i.val

def intrinsic (X : Model n) : Table (n+1) := fun i j => dist (point X i) (point X j)

/-- One intrinsic bottleneck works simultaneously for all marked subsets. -/
theorem disk_marks (X : Model n) :
    ∃ b, Bottleneck (intrinsic X) b ∧ PositiveUltra b ∧
      ∀ R : Group (n+1), R.Nonempty →
        Real.sqrt 3 / 2 * mst b R ≤ steiner dist (R.image (point X)) := by
  have inj : Function.Injective (point X) := fun i j e =>
    Fin.ext (X.distinct (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) e)
  obtain ⟨b,hb,u,le⟩ := intrinsic_table (intrinsic X) (fun _ _ => dist_comm _ _)
    (fun _ _ => dist_nonneg) (fun _ _ h => dist_pos.mpr (inj.ne h))
  have size : 2 ≤ n + 1 := by have := X.pattern.size; omega
  let D : LabelMetric (n+1) := ⟨b,size,u⟩
  have low : ∀ i j, costs D id i j ≤
      Moments.Collapse.cornerDist X.pattern.faces n X.p i.val j.val := by
    intro i j
    rw [← X.dist_mark (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)]
    exact le i j
  obtain ⟨φ,hφ⟩ := positive_disk_coordinates (X := X) (D := D) (lab := id) low
  have sites (i : Fin (n+1)) : φ (point X i) = vertex i := by
    simpa only [point,at_symbol,id_eq] using hφ.corner _ (Nat.le_of_lt_succ i.isLt)
  have law : Law (fun x y : X.Space => dist x y) (heightSum b univ) (mix b id φ) :=
    norm_law size u u (fun _ _ => le_rfl) (fun _ _ => dist_nonneg)
      hφ.nonneg hφ.total hφ.bound
  exact ⟨b,hb,u,fun _ ne => marked_metric dist_comm (fun _ _ => dist_nonneg)
    u ne (point X) φ sites law⟩

end UltrametricPotentials.Network
