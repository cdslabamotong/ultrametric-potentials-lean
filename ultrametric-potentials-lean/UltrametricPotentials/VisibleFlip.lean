import VisibleBend
import ExposePair
/-! The finite alphabet consists of the original numbered corner occurrences.
Even coincident developed coordinates give different symbols. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j a b c d : ℕ} {M : Model n} {s t u : ℝ} {U V : Set M.Space}
variable {A B : Arm (Fin (n+1))} {S T : Disk (Fin (n+1))} {K H : Pattern n} {q : Config}

theorem index_inj (hi : i ≤ n) (hj : j ≤ n) (e : index n i = index n j) : i = j := by
  simpa [index,hi,hj] using congrArg Fin.val e

theorem strict_index (K : Pattern n) (q : Config) :
    StrictFaces K.faces (place q ∘ index n) ↔ StrictFaces K.faces q := by
  have e {x y z} (xy : x < y) (yz : y < z) (m : ({x,y,z} : Finset ℕ) ∈ K.faces) :
      area ((place q ∘ index n) x) ((place q ∘ index n) y) ((place q ∘ index n) z) =
        area (q x) (q y) (q z) := by
    have zn := (K.split.indices m (by simp : z ∈ ({x,y,z} : Finset ℕ))).2
    simp only [Function.comp_apply,at_index (by omega : x ≤ n),at_index (by omega : y ≤ n),at_index zn]
  constructor
  · intro h x y z xy yz m; rw [← e xy yz m]; exact h _ _ _ xy yz m
  intro h x y z xy yz m; rw [e xy yz m]; exact h _ _ _ xy yz m

theorem outer_positive (code : Code (index n) 0 n K.faces A) (pos : StrictFaces K.faces q) :
    Positive (place q) (outer (index n) n A) :=
  ⟨code_positive code ((strict_index K q).mpr pos),trivial⟩

theorem BendAt.indexed (g : BendAt M i j a b c d s t u) :
    let f := place M.p ∘ index n
    PairPos (f a) (f b) (f c) (f d) ∧
    Downward (M.p i) (M.p j) (f a) (f b) (f c) (f d) s t u := by
  have an := (M.pattern.split.indices g.first (by simp : a ∈ ({a,b,c} : Finset ℕ))).2
  have bn := (M.pattern.split.indices g.first (by simp : b ∈ ({a,b,c} : Finset ℕ))).2
  have cn := (M.pattern.split.indices g.first (by simp : c ∈ ({a,b,c} : Finset ℕ))).2
  have dn := (M.pattern.split.indices g.second (by simp : d ∈ ({a,d,b} : Finset ℕ))).2
  simp only [Function.comp_apply,at_index an,at_index bn,at_index cn,at_index dn]
  exact ⟨g.pos,g.down⟩

/-- The very same bend is exposed by changes of cut alone. -/
theorem BendAt.expose (g : BendAt M i j a b c d s t u)
    (code : Code (index n) 0 n M.pattern.faces A) :
    ∃ L R B C, Recut (outer (index n) n A)
      (focus (index n a) (index n b) (index n c) (.fork L (index n d) R) B C) :=
  expose_pair (code_simple code (fun _ x _ y => index_inj x y)) (outer_positive code M.pos)
    (code_face code g.first) (code_face code g.second) g.indexed.1

/-- One change of diagonal, with any necessary preliminary changes of cut. -/
theorem task_B (ij : i < j) (jn : j ≤ n)
    (visible : VisibleDiagonal M.dev M.marks M.mark n i j)
    (absent : ¬ Link M.pattern.faces i j) (code : Code (index n) 0 n M.pattern.faces A) :
    ∃ a b c d s t u, BendAt M i j a b c d s t u ∧
      ∃ L R B C, let f := index n
                 let old := outer f n A
                 let exposed := focus (f a) (f b) (f c) (.fork L (f d) R) B C
                 let new := focus (f d) (f c) (f a) (.fork R (f b) B) C L
                 let p := place (n:=n) M.p
                 let w := height (M.p i) (M.p j)
                 Recut old exposed ∧ phi w p exposed = phi w p old ∧
                 Steps (M.p i) (M.p j) p old new ∧ phi w p new < phi w p old := by
  obtain ⟨a,b,c,d,s,t,u,g,_⟩ := (Missing.mk ij jn visible absent).peak
  obtain ⟨L,R,B,C,r⟩ := g.expose code
  have start := r.steps (M.p i) (M.p j) (place M.p)
  have pos := start.positive (outer_positive code M.pos)
  have down := g.indexed.2
  have dec := (task_A_disk.{0} pos down).2.2.2.1
  exact ⟨a,b,c,d,s,t,u,g,L,R,B,C,r,r.cost _ _,
    start.trans (.replace g.indexed.1 (down.strict g.indexed.1)),dec.trans_eq (r.cost _ _)⟩

theorem task_B_disk (h : Missing M i j) (code : Code (index n) 0 n M.pattern.faces A) :
    let old := outer (index n) n A
    let p := place (n:=n) M.p
    let w := height (M.p i) (M.p j)
    ∃ T, Steps (M.p i) (M.p j) p old T ∧ phi w p T < phi w p old ∧
      Positive p T ∧ T.size = old.size ∧ List.IsRotated old.rim T.rim ∧
      ∀ (Y : Type*) [MetricSpace Y] (k : ℝ) (Q : Rule (Fin (n+1)) Y),
        Solves p k Q old ↔ Solves p k Q T := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,r,d⟩ := task_B h.ij h.jn h.visible h.absent code
  exact ⟨_,r,d,r.positive (outer_positive code M.pos),r.size,r.rim,fun _ _ _ _ => r.preserve⟩

end UltrametricPotentials.Moments.Flip

