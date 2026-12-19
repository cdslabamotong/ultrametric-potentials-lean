import ReductionStop

/-! Anchor values and prescribed traces. The test P may require an affine
value at each parameter. A zero side is entirely fixed by its endpoint. -/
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

def Ends (p : α → Plane) (v : α → Y) : Rule α Y :=
  fun a b f => f (p a) = v a ∧ f (p b) = v b

def TightRule (p : α → Plane) (v : α → Y) (u : α → α → ℝ)
    (P : Y → Y → ℝ → Y → Prop) : Rule α Y :=
  fun a b f => Ends p v a b f ∧
    (p a ≠ p b → length (p a) (p b) = u a b →
      ∀ t ∈ Set.Icc (0:ℝ) 1, P (v a) (v b) t (f (point (p a) (p b) t)))

def Anchors (p : α → Plane) (v : α → Y) (Q : Rule α Y) :=
  ∀ a b f, Q a b f → Ends p v a b f

omit [MetricSpace Y] in
theorem ends_anchor (p : α → Plane) (v : α → Y) : Anchors p v (Ends p v) :=
  fun _ _ _ h => h

omit [MetricSpace Y] in
theorem tight_anchor (p : α → Plane) (v : α → Y) (u : α → α → ℝ)
    (P : Y → Y → ℝ → Y → Prop) : Anchors p v (TightRule p v u P) :=
  fun _ _ _ h => h.1

theorem Fits.ends (h : Fits p k Q A a b f) (anc : Anchors p v Q) :
    Ends p v a b f := by
  induction A generalizing a b f with
  | side =>
    obtain ⟨_,g,m,e⟩ := (show Accept _ _ _ _ _ _ from h)
    exact ⟨(e (start _ _)).trans (anc _ _ _ m).1,(e (finish _ _)).trans (anc _ _ _ m).2⟩
  | fork L c R l r =>
    rw [Fits] at h
    obtain ⟨g,_,e,m,n⟩ := h
    exact ⟨(e (start _ _)).trans (l m).1,(e (finish _ _)).trans (r n).2⟩

/-- Congruence at one exposed end of a triangulated arm. -/
theorem change_first {a' : α} (z : p a = p a')
    (e : ∀ i g, Q a i g ↔ Q a' i g) :
    Fits p k Q A a b f ↔ Fits p k Q A a' b f := by
  induction A generalizing b f with
  | side => simp only [Fits,Accept,z,e]
  | fork L c R l _ =>
    simp only [Fits,z,l (b:=c)]

theorem add_side (short : Short k (seg (p a) (p b)) f) (h : Q a b f) :
    Fits p k Q .side a b f := ⟨short,f,h,Set.eqOn_refl _ _⟩

theorem close_arm (h : Fits p k (Ends p v) A a b f) :
    Solves p k (Ends p v) ⟨a,b,A,.side⟩ := by
  have e := h.ends (ends_anchor p v)
  exact ⟨f,h,add_side (by rw [seg_swap]; exact h.short) ⟨e.2,e.1⟩⟩

theorem side_bound {f : Plane → X} (h : Fits p 1 (Ends p w) A a b f) :
    dist (w a) (w b) ≤ length (p a) (p b) := by
  have e := h.ends (ends_anchor p w)
  have l := h.short _ (start _ _) _ (finish _ _)
  rwa [e.1,e.2,one_mul] at l

structure Data (w : α → X) (v : α → Y) (u : α → α → ℝ) : Prop where
  bound : ∀ a b, u a b ≤ dist (w a) (w b)
  symm : ∀ a b, u a b = u b a
  ultra : ∀ a b c, u a b ≤ max (u a c) (u c b)
  identify : ∀ a b, w a = w b → v a = v b

omit [MetricSpace Y] in
theorem Data.same (h : Data w v u) (e : w a = w b) (i : α) : u a i = u b i ∨
    (u a i ≤ 0 ∧ u b i ≤ 0) := by
  have l := h.bound a b
  rw [e,dist_self] at l
  have x := h.ultra a i b
  have y := h.ultra b i a
  rw [h.symm b a] at y
  rcases le_max_iff.mp x with x|x <;> rcases le_max_iff.mp y with y|y
  · exact .inr ⟨x.trans l,y.trans l⟩
  · exact .inr ⟨x.trans l,y.trans (x.trans l)⟩
  · exact .inr ⟨x.trans (y.trans l),y.trans l⟩
  exact .inl (le_antisymm x y)

omit [MetricSpace Y] in
theorem Data.rule (h : Data w v u) (z : p a = p b) (e : w a = w b) (i : α) (f : Plane → Y) :
    TightRule p v u P a i f ↔ TightRule p v u P b i f := by
  simp only [TightRule,Ends,z,h.identify a b e]
  rcases h.same e i with eq|l
  · rw [eq]
  have no (ne : p b ≠ p i) := len_pos ne
  exact and_congr_right fun _ => ⟨fun _ ne eq => (not_le.mpr (no ne) (eq.trans_le l.2)).elim,
    fun _ ne eq => (not_le.mpr (no ne) (eq.trans_le l.1)).elim⟩


end UltrametricPotentials.Moments.Reduce
