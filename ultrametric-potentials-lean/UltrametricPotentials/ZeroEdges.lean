import BoundaryRules
/-! A zero diagonal separates two disks. A zero boundary edge produces
one smaller disk, with both surviving arms sharing a single trace. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Reduce
open Intrinsic Perturb Vary
open scoped Classical
variable {α : Type} {Y : Type*} [MetricSpace Y] {p : α → Plane} {a b c d : α}
  {k t : ℝ} {f g : Plane → Y}
variable {A B C L R : Arm α} {S : Disk α} {Q : Rule α Y}
variable {X : Type*} [MetricSpace X] {w : α → X} {v : α → Y}
  {u : α → α → ℝ} {P : Y → Y → ℝ → Y → Prop}

theorem collapse_identify (z : p a = p b)
    (h : Solves p 1 (Ends p w) (focus a b c A B C)) : w a = w b := by
  obtain ⟨f,m,_⟩ := h
  have e := m.ends (ends_anchor p w)
  exact e.1.symm.trans ((congrArg f z).trans e.2)

theorem zero_join (z : p a = p b) (anc : Anchors p v Q)
    (l : Solves p k Q ⟨a,b,A,.side⟩) (r : Solves p k Q ⟨a,b,.side,R⟩) :
    Solves p k Q ⟨a,b,A,R⟩ := by
  obtain ⟨f,hf,_⟩ := l
  obtain ⟨g,hg,j⟩ := r
  have e := (hg.ends anc).1.trans (hf.ends anc).1.symm
  refine ⟨g,hf.change ?_,j⟩
  intro x hx
  rw [← z] at hx
  rw [seg_self hx]
  exact e

theorem zero_split (h : Solves p k (Ends p w) ⟨a,b,A,R⟩) :
    Solves p k (Ends p w) ⟨a,b,A,.side⟩ ∧ Solves p k (Ends p w) ⟨a,b,.side,R⟩ := by
  obtain ⟨_,l,r⟩ := h
  exact ⟨close_arm l,(solve_swap (S:=⟨b,a,R,.side⟩)).mpr (close_arm r)⟩

theorem zero_base (z : p a = p b) (x : Plane) :
    tri (p a) (p b) x = seg (p a) x := by
  rw [← z,← rotate_tri,flat_tri (start _ _)]
  
theorem merge_forward (z : p a = p b)
    (e : ∀ i f, Q a i f ↔ Q b i f) (h : Solves p k Q (focus a b c .side B C)) :
    Solves p k Q ⟨a,c,B,C⟩ := by
  obtain ⟨f,_,_,l,r⟩ := focus_iff.mp h
  exact ⟨f,(change_first z e).mpr l,r⟩

theorem merge_reverse (z : p a = p b) (e : ∀ i f, Q a i f ↔ Q b i f)
    (anc : Anchors p v Q) (same : v a = v b) (allow : ∀ f, Ends p v a b f → Q a b f)
    (h : Solves p k Q ⟨a,c,B,C⟩) : Solves p k Q (focus a b c .side B C) := by
  obtain ⟨f,l,r⟩ := h
  have e₁ := (l.ends anc).1
  have e₂ : f (p b) = v b := by rw [← z,← same]; exact e₁
  have u : Short k (tri (p a) (p b) (p c)) f := by rw [zero_base z]; exact l.short
  exact focus_iff.mpr ⟨f,u,add_side (u.sub (edge₁ _ _ _)) (allow _ ⟨e₁,e₂⟩),
    (change_first z e).mp l,r⟩

theorem merge_iff (z : p a = p b) (same : v a = v b) :
    Solves p k (Ends p v) (focus a b c .side B C) ↔ Solves p k (Ends p v) ⟨a,c,B,C⟩ := by
  have e : ∀ i f, Ends p v a i f ↔ Ends p v b i f := by simp only [Ends,z,same,implies_true]
  exact ⟨merge_forward z e,merge_reverse z e (ends_anchor p v) same (fun _ h => h)⟩

theorem all_first {y : α} (z : p a = p y) :
    All (fun i j l => 0 ≤ area (p i) (p j) (p l)) B a b ↔
    All (fun i j l => 0 ≤ area (p i) (p j) (p l)) B y b := by
  induction B generalizing b with
  | side => simp [All]
  | fork L c R l _ => simp only [All,z,l (b:=c)]

def Smaller (p : α → Plane) (w : α → X) (k : ℝ) (Q : Rule α Y) (n : ℕ) :=
  ∀ T : Disk α, T.size < n → Valid p T → Solves p 1 (Ends p w) T → Solves p k Q T

theorem reduce_zero (data : Data w v u) (z : p a = p b)
    (ok : Valid p (focus a b c A B C)) (h : Solves p 1 (Ends p w) (focus a b c A B C))
    (ih : Smaller p w k (TightRule p v u P) (focus a b c A B C).size) :
    Solves p k (TightRule p v u P) (focus a b c A B C) := by
  have e := collapse_identify z h
  cases A with
  | side =>
    obtain ⟨_,_,l,r⟩ := focus_valid.mp ok
    have m := (merge_iff z e).mp h
    have less : (Disk.mk a c B C).size < (focus a b c .side B C).size := by
      simp only [focus,Disk.size,Arm.size]; omega
    have small := ih _ less ⟨(all_first z).mpr l,r⟩ m
    exact merge_reverse z (data.rule z e) (tight_anchor p v u P) (data.identify _ _ e)
      (fun _ m => ⟨m,fun ne => (ne z).elim⟩) small
  | fork L d R =>
    obtain ⟨l,r⟩ := zero_split (A:=.fork L d R) (R:=.fork B c C) (a:=a) (b:=b) h
    apply zero_join (R:=.fork B c C) (A:=.fork L d R) z (tight_anchor p v u P)
    · exact ih _ (by simp only [Disk.size,focus,Arm.size]; omega) ⟨ok.1,trivial⟩ l
    exact ih _ (by simp only [Disk.size,focus,Arm.size]; omega) ⟨trivial,ok.2⟩ r


end UltrametricPotentials.Moments.Reduce
