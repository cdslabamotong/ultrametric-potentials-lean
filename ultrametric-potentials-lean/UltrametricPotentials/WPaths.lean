import PolygonMetric
import ProjectionFirm
import FanWalk
/-! Intrinsic Euclidean distance on actual subsets of the plane. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Wolenski
open Set Intrinsic Moments Moments.Perturb
open scoped Classical
abbrev Region := Set Plane
variable {U V R : Region} {x y z : Plane} {s t a b L K : ℝ}

inductive Built : Region → Prop
  | base (U : Region) : IsCompact U → U.Nonempty → Convex ℝ U → Built U
  | join {U V : Region} : Built U → Built V → (U ∩ V).Nonempty →
      Convex ℝ (U ∩ V) → Built (U ∪ V)

theorem Built.compact (h : Built R) : IsCompact R := by
  induction h with
  | base _ c _ _ => exact c
  | join _ _ _ _ i j => exact i.union j

theorem Built.nonempty (h : Built R) : R.Nonempty := by
  induction h with
  | base _ _ n _ => exact n
  | join _ _ _ _ i _ => exact i.mono subset_union_left

/-- A real upper bound on the length of any continuous curve.
The increasing budget need not be continuous or strictly increasing. -/
def Cost (R : Region) (x y : Plane) (L : ℝ) : Prop :=
  ∃ (a b : ℝ) (f : ℝ → Plane) (c : ℝ → ℝ), a ≤ b ∧
    ContinuousOn f (Icc a b) ∧ MapsTo f (Icc a b) R ∧ f a = x ∧ f b = y ∧
    c b - c a ≤ L ∧ ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      length (f s) (f t) ≤ c t - c s

def d (R : Region) (x y : Plane) : ℝ := sInf {L | Cost R x y L}

theorem Cost.lower (h : Cost R x y L) : length x y ≤ L := by
  obtain ⟨a,b,f,c,ab,_,_,rfl,rfl,hk,hf⟩ := h
  exact (hf a b le_rfl ab le_rfl).trans hk

theorem Cost.bound (h : Cost R x y L) : d R x y ≤ L :=
  csInf_le ⟨length x y, fun _ w => Cost.lower w⟩ h

theorem Cost.mono (h : Cost U x y L) (sub : U ⊆ R) : Cost R x y L := by
  obtain ⟨a,b,f,c,ab,hf,m,e,g,k,h⟩ := h
  exact ⟨a,b,f,c,ab,hf,m.mono_right sub,e,g,k,h⟩

theorem Cost.reverse (h : Cost R x y L) : Cost R y x L := by
  obtain ⟨a,b,f,c,ab,hf,m,rfl,rfl,k,h⟩ := h
  have mp : MapsTo (fun t => -t) (Icc (-b) (-a)) (Icc a b) := fun t ht =>
    ⟨by change a ≤ -t; exact le_neg.mp ht.2,by change -t ≤ b; exact neg_le.mp ht.1⟩
  refine ⟨-b,-a,f ∘ Neg.neg,fun t => -c (-t),neg_le_neg ab,
    hf.comp continuous_neg.continuousOn mp,m.comp mp,by simp,by simp,?_,?_⟩
  · simpa [add_comm] using k
  intro u v hu uv hv
  simp only [Function.comp_apply,neg_sub_neg]
  rw [length_symmetric]
  exact h (-v) (-u) (by linarith only [hv]) (neg_le_neg uv) (by linarith only [hu])

theorem Cost.append (p : Cost R x y L) (q : Cost R y z K) : Cost R x z (L+K) := by
  obtain ⟨a,b,f,c,ab,hf,m,rfl,rfl,k,h⟩ := p
  obtain ⟨u,v,g,e,uv,hg,n,eq,rfl,l,j⟩ := q
  let τ := fun r : ℝ => r - b + u
  let w := v - u + b
  have bw : b ≤ w := by unfold w; linarith
  have τb : τ b = u := by simp [τ]
  have τw : τ w = v := by unfold τ w; ring
  have inc : Monotone τ := by intro i j hij; unfold τ; linarith only [hij]
  have mt : MapsTo τ (Icc b w) (Icc u v) :=
    fun _ hr => ⟨τb.ge.trans (inc hr.1),(inc hr.2).trans τw.le⟩
  let F := fun r => if r ≤ b then f r else g (τ r)
  let C := fun r => if r ≤ b then c r else e (τ r) - e u + c b
  have left (r) (hr : r ≤ b) : F r = f r ∧ C r = c r := by simp [F,C,hr]
  have right (r) (hr : b ≤ r) : F r = g (τ r) ∧ C r = e (τ r) - e u + c b := by
    rcases hr.eq_or_lt with rfl|lt
    · simp [F,C,τb,eq]
    · simp [F,C,not_le.mpr lt]
  refine ⟨a,w,F,C,ab.trans bw,?_,?_,(left a ab).1,by rw [(right w bw).1,τw],?_,?_⟩
  · rw [← Icc_union_Icc_eq_Icc ab bw]
    exact ContinuousOn.union_isClosed isClosed_Icc isClosed_Icc
      (hf.congr fun r hr => (left r hr.2).1)
      ((hg.comp (show Continuous τ by unfold τ; fun_prop).continuousOn mt).congr
        fun r hr => (right r hr.1).1)
  · intro r hr
    rcases le_total r b with rb|br
    · rw [(left r rb).1]; exact m ⟨hr.1,rb⟩
    rw [(right r br).1]; exact n (mt ⟨br,hr.2⟩)
  · rw [(left a ab).2,(right w bw).2,τw]; linarith only [k,l]
  intro r t ar rt tw
  by_cases tb : t ≤ b
  · rw [(left r (rt.trans tb)).1,(left t tb).1,(left r (rt.trans tb)).2,(left t tb).2]
    exact h r t ar rt tb
  have bt := le_of_not_ge tb
  rw [(right t bt).1,(right t bt).2]
  have tv := (mt ⟨bt,tw⟩).2
  rcases le_total r b with rb|br
  · rw [(left r rb).1,(left r rb).2]
    have jt := j u (τ t) le_rfl (mt ⟨bt,tw⟩).1 tv
    rw [eq] at jt
    linarith only [jt,h r b ar rb le_rfl,triangle_length (f r) (f b) (g (τ t))]
  rw [(right r br).1,(right r br).2]
  linarith only [j (τ r) (τ t) (mt ⟨br,rt.trans tw⟩).1 (inc rt) tv]

theorem line_cost (h : segment ℝ x y ⊆ R) : Cost R x y (length x y) := by
  refine ⟨0,1,point x y,fun r => r*length x y,zero_le_one,?_,?_,?_,?_,?_,?_⟩
  · unfold point lin; fun_prop
  · intro r hr
    exact h (EligibleGraph.mem_segment_iff.mpr ⟨r,hr,rfl⟩)
  · simp [point,lin]
  · simp [point,lin]
  · simp
  · intro s t _ st _
    rw [segment_length x y st,sub_mul]

theorem Built.finite (h : Built R) (a : x ∈ R) (b : y ∈ R) : ∃ l, Cost R x y l := by
  induction h generalizing x y with
  | base _ _ _ cv => exact ⟨_,line_cost (cv.segment_subset a b)⟩
  | @join U V _ _ ne _ i j =>
    obtain ⟨p,hp,hq⟩ := ne
    have via (w) (hw : w ∈ U ∪ V) : ∃ l, Cost (U ∪ V) w p l := by
      rcases hw with hw|hw
      · obtain ⟨l,c⟩ := i hw hp; exact ⟨l,c.mono subset_union_left⟩
      obtain ⟨l,c⟩ := j hw hq; exact ⟨l,c.mono subset_union_right⟩
    obtain ⟨_,r⟩ := via _ a
    obtain ⟨_,s⟩ := via _ b
    exact ⟨_,r.append s.reverse⟩

theorem Built.lower (h : Built R) (a : x ∈ R) (b : y ∈ R) : length x y ≤ d R x y :=
  le_csInf (show {l | Cost R x y l}.Nonempty from h.finite a b) fun _ w => Cost.lower w

theorem Built.symm (h : Built R) (a : x ∈ R) (b : y ∈ R) : d R x y = d R y x :=
  le_antisymm (le_csInf (h.finite b a) fun _ w => (Cost.reverse w).bound)
    (le_csInf (h.finite a b) fun _ w => (Cost.reverse w).bound)

theorem Built.tri (h : Built R) (a : x ∈ R) (b : y ∈ R) (c : z ∈ R) :
    d R x z ≤ d R x y + d R y z := by
  rw [← sub_le_iff_le_add]
  apply le_csInf (h.finite a b)
  intro l p
  rw [sub_le_iff_le_add,add_comm,← sub_le_iff_le_add]
  exact le_csInf (h.finite b c) (fun _ q => sub_le_iff_le_add.mpr
    (by rw [add_comm]; exact (Cost.append p q).bound))
end UltrametricPotentials.Wolenski
