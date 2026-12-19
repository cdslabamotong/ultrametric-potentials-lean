import ChordCrossings
/-! Absolute heights interpolated using the material barycentric coordinates.
Even at a seam the value is unambiguous. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j a b c d : ℕ} {M : Model n} {s t u : ℝ} {U V : Set M.Space}

def liftWeight (M : Model n) (w : Plane → ℝ) (z : M.Space) : ℝ :=
  ∑ k ∈ vertices n, M.raw z k * w (M.p k)

def profile (M : Model n) (i j : ℕ) (t : ℝ) :=
  liftWeight M (height (M.p i) (M.p j)) (traceAt M i j t)

theorem lift_mark (M : Model n) (w : Plane → ℝ) (hi : i ≤ n) :
    liftWeight M w (M.mark i) = w (M.p i) := by
  simp [liftWeight,M.raw_mark hi,corner,ite_mul,mem_vertices.mpr hi]

theorem lift_tile (w : Plane → ℝ) (m : ({a,b,c} : Finset ℕ) ∈ M.pattern.faces)
    (p : 0 < area (M.p a) (M.p b) (M.p c)) {z : M.Space} (hz : z ∈ M.tile {a,b,c}) :
    liftWeight M w z = interp w (M.p a) (M.p b) (M.p c) (M.dev z) := by
  have ab : a ≠ b := by rintro rfl; simp at p
  have ac : a ≠ c := by rintro rfl; simp at p
  have bc : b ≠ c := by rintro rfl; simp at p
  have x : M.raw z ∈ simplex {a,b,c} := hz
  have e := x.2.1
  simp [ab,ac,bc] at e
  have r : M.raw z a = 1 - M.raw z b - M.raw z c := by linarith only [e]
  have sum (f : ℕ → ℝ) : (∑ k ∈ vertices n, M.raw z k * f k) =
      (1 - M.raw z b - M.raw z c) * f a + M.raw z b * f b + M.raw z c * f c := by
    rw [← sum_subset (M.pattern.face_bound m) (f:=fun k => M.raw z k * f k)
      (fun k _ h => by simp only [x.2.2 k h,zero_mul])]
    simp [ab,ac,bc,r,add_assoc]
  have mix : M.dev z = mix3 (M.p a) (M.p b) (M.p c) (M.raw z b) (M.raw z c) := by
    simp only [Model.dev,position,sum (fun k => (M.p k).1),sum (fun k => (M.p k).2),mix3]
  rw [mix,interp_mix p]
  exact sum (fun k => w (M.p k))

/-- Orient the common edge to put the incoming face on its left.
The edge parameter is strictly between zero and one. -/
theorem facing (m : U ∈ M.faces) (k : V ∈ M.faces) (ne : U ≠ V)
    {z : M.Space} (hz : z ∈ U ∩ V) (out : z ∉ M.marks) :
    ∃ a b c d, {a,b,c} ∈ M.pattern.faces ∧ {a,d,b} ∈ M.pattern.faces ∧
      U = M.tile {a,b,c} ∧ V = M.tile {a,d,b} ∧
      PairPos (M.p a) (M.p b) (M.p c) (M.p d) ∧
      ∃ v ∈ Set.Ioo (0:ℝ) 1, M.dev z = point (M.p a) (M.p b) v := by
  obtain ⟨a,b,c,d,ab,bn,ca,cb,da,db,cd,f,g,e,l,eq⟩ :=
    M.shared_indices m k ne hz out
  have sides := third_sides M.pattern.split f g ab ca cb da db cd
  have first := order_area M.pos f ab ca cb
  have second := order_area M.pos g ab da db
  obtain ⟨v,hv,x⟩ := M.inner_edge ab bn (eq ▸ hz) out
  by_cases h : a < c ∧ c < b
  · have r : ({b,d,a} : Finset ℕ) = {a,b,d} := by rw [pair_comm d a,Finset.insert_comm b a]
    have q : ({b,a,c} : Finset ℕ) = {a,b,c} := Finset.insert_comm ..
    refine ⟨b,a,c,d,by rwa [q],by rwa [r],by rwa [q],by rwa [r],⟨?_,?_⟩,
      1-v,⟨sub_pos.mpr hv.2,sub_lt_self _ hv.1⟩,x.trans (rev ..)⟩
    · rw [flip,neg_pos]; exact first.1 h
    rw [rotate (M.p a) (M.p b) (M.p d)]; exact second.2 (sides.mp h)
  have r : ({a,d,b} : Finset ℕ) = {a,b,d} := by rw [pair_comm d b]
  refine ⟨a,b,c,d,f,by rwa [r],e,by rwa [r],⟨first.2 h,?_⟩,v,hv,x⟩
  rw [flipRight,neg_pos]
  exact second.1 (by omega)

namespace Missing
variable (h : Missing M i j)
include h

theorem at_ends : profile M i j 0 = 0 ∧ profile M i j 1 = 0 := by
  simp only [profile,traceAt,M.cat.start,M.cat.stop,lift_mark M _ h.bound,
    lift_mark M _ h.jn,height,repeatLeft,repeatRight,abs_zero,and_self]

theorem affine_on (m : ({a,b,c} : Finset ℕ) ∈ M.pattern.faces)
    (p : 0 < area (M.p a) (M.p b) (M.p c)) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (x : traceAt M i j t ∈ M.tile {a,b,c}) :
    profile M i j t = interp (height (M.p i) (M.p j)) (M.p a) (M.p b) (M.p c)
      (point (M.p i) (M.p j) t) := by
  rw [profile,lift_tile _ m p x,h.develop ht]

theorem positive_crossing (ht : CrossAt M i j t) : 0 < profile M i j t := by
  obtain ⟨u,U,m,V,k,ne,x⟩ := ht
  obtain ⟨a,b,c,d,ab,bn,_,_,_,_,_,f,_,e,_,eq⟩ := M.shared_indices m k ne x (h.unmarked u)
  have tr := h.transverse ⟨ab,_,f,by simp,by simp⟩ u (eq ▸ x)
  obtain ⟨r,hr,y⟩ := M.inner_edge ab bn (eq ▸ x) (h.unmarked u)
  let w := height (M.p i) (M.p j)
  have somePos : 0 < w (M.p a) ∨ 0 < w (M.p b) := by
    simp only [w,height,abs_pos]
    by_contra! z
    obtain ⟨v,hv⟩ := line_param h.apart z.1
    obtain ⟨l,hl⟩ := line_param h.apart z.2
    apply tr
    rw [hv,hl]
    constructor <;> simp only [area,Tight.orient,point,lin] <;> ring
  have pos := blend_strict hr (show 0 ≤ w (M.p a) from abs_nonneg _)
    (show 0 ≤ w (M.p b) from abs_nonneg _) somePos
  change 0 < liftWeight M w (traceAt M i j t)
  have hm : traceAt M i j t ∈ M.tile {a,b,c} := e ▸ x.1
  rcases lt_or_gt_of_ne (area_ne M.pos f ab.ne (by assumption) (by assumption)) with l|l
  · have p : 0 < area (M.p a) (M.p c) (M.p b) := by rw [flipRight,neg_pos]; exact l
    rw [pair_comm b c] at f hm
    rw [lift_tile w f p hm,y,interp_along,(interp_nodes p w).1,(interp_nodes p w).2.2]
    exact pos
  rw [lift_tile w f l hm,y,interp_along,(interp_nodes l w).1,(interp_nodes l w).2.1]
  exact pos

end Missing

end UltrametricPotentials.Moments.Flip

