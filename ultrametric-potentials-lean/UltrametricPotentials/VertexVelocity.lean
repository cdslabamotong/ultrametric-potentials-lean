import VariationRate
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Vary
open Filter Topology Perturb

abbrev Config := ℕ → Plane
def Vel (f : ℝ → Plane) (a b : Plane) : Prop :=
  Rate (fun t => (f t).1) a.1 b.1 ∧ Rate (fun t => (f t).2) a.2 b.2

def Jet (f : ℝ → Config) (p u : Config) : Prop :=
  ∀ i, Vel (fun t => f t i) (p i) (u i)

def ds (a b u v : Plane) := 2*((b.1-a.1)*(v.1-u.1)+(b.2-a.2)*(v.2-u.2))
def change (p u : Config) (i j : ℕ) := ds (p i) (p j) (u i) (u j)

variable {f g : ℝ → Plane} {a b u v : Plane} {r s : ℝ → ℝ} {p x : Config} {q : ℝ → Config}

theorem Vel.start (h : Vel f a u) : f 0 = a := Prod.ext h.1.at_zero h.2.at_zero
theorem Vel.cont (h : Vel f a u) : ContinuousAt f 0 := h.1.cont.prodMk h.2.cont
theorem Vel.unique (h : Vel f a u) (k : Vel f a v) : u = v :=
  Prod.ext (h.1.unique k.1) (h.2.unique k.2)
theorem Vel.const (a : Plane) : Vel (fun _ => a) a (0,0) := ⟨rc _,rc _⟩

theorem Vel.sq (h : Vel f a u) (k : Vel g b v) :
    Rate (fun t => distSq (f t) (g t)) (distSq a b) (ds a b u v) := by
  have e := (h.1.sub k.1).square.add (h.2.sub k.2).square
  rwa [show ds a b u v = 2*(a.1-b.1)*(u.1-v.1)+2*(a.2-b.2)*(u.2-v.2) by unfold ds; ring]

theorem Jet.start (h : Jet q p x) : q 0 = p := funext fun i => (h i).start
theorem Jet.cont (h : Jet q p x) : ContinuousAt q 0 := continuousAt_pi.mpr fun i => (h i).cont
theorem Jet.edge (h : Jet q p x) (i j : ℕ) :
    Rate (fun t => distSq (q t i) (q t j)) (distSq (p i) (p j)) (change p x i j) :=
  (h i).sq (h j)

theorem ds_swap (a b u v : Plane) : ds b a v u = ds a b u v := by unfold ds; ring

theorem Vel.distance (h : Vel f a u) (k : Vel g b v) {d : ℝ}
    (pos : 0 < d) (len : distSq a b = d^2) :
    Rate (fun t => length (f t) (g t)) d (ds a b u v / (2*d)) := by
  have e := h.sq k
  rw [len] at e
  have z := e.sqrt (sq_pos_of_pos pos)
  rw [Real.sqrt_sq pos.le] at z
  exact z

namespace Smooth
theorem const (r : ℝ) : Smooth (fun _ => r) := (rc r).smooth
theorem add (h : Smooth r) (k : Smooth s) : Smooth (fun t => r t + s t) :=
  (h.choose_spec.add k.choose_spec).smooth
theorem sub (h : Smooth r) (k : Smooth s) : Smooth (fun t => r t - s t) :=
  (h.choose_spec.sub k.choose_spec).smooth
theorem mul (h : Smooth r) (k : Smooth s) : Smooth (fun t => r t * s t) :=
  (h.choose_spec.mul k.choose_spec).smooth
theorem div (h : Smooth r) (k : Smooth s) (pos : 0 < s 0) : Smooth (fun t => r t / s t) :=
  (h.choose_spec.div k.choose_spec pos).smooth
theorem square (h : Smooth r) : Smooth (fun t => r t ^ 2) := h.choose_spec.square.smooth
theorem sqrt (h : Smooth r) (pos : 0 < r 0) : Smooth (fun t => Real.sqrt (r t)) :=
  (h.choose_spec.sqrt pos).smooth

theorem signed (h : Smooth r) (pos : 0 < r 0) (e : ℝ) :
    Smooth (fun t => signedRoot e (r t)) := by
  have k := h.sqrt pos
  by_cases d : e < 0
  · simpa only [signedRoot,if_pos d,zero_sub] using (const 0).sub k
  simpa only [signedRoot,if_neg d] using k

end Smooth

theorem triangle_velocity (h : Vel f a u) (k : Vel g b v)
    (hr : Smooth r) (hs : Smooth s) {z : Plane}
    (first : r 0 = distSq a z) (second : s 0 = distSq b z) (nz : area a b z ≠ 0) :
    ∃ w, Vel (fun t => rebuild (f t) (g t) (r t) (s t) (area a b z)) z w := by
  have base := (h.sq k).smooth
  have pos : 0 < distSq (f 0) (g 0) := by rw [h.start,k.start]; exact positive_base nz
  have j : Smooth (fun t => proj (f t) (g t) (r t) (s t)) :=
    ((base.add hr).sub hs).div (Smooth.const 2) (by norm_num)
  have m : Smooth (fun t => disc (f t) (g t) (r t) (s t)) := (base.mul hr).sub j.square
  have good : 0 < disc (f 0) (g 0) (r 0) (s 0) := by
    rw [h.start,k.start,first,second,disc_original]; exact sq_pos_of_ne_zero nz
  have l := m.signed good (area a b z)
  have X := (k.1.sub h.1).smooth
  have Y := (k.2.sub h.2).smooth
  let Q := fun t => rebuild (f t) (g t) (r t) (s t) (area a b z)
  have left : Smooth (fun t => (Q t).1) :=
    h.1.smooth.add (((j.mul X).sub (l.mul Y)).div base pos)
  have right : Smooth (fun t => (Q t).2) :=
    h.2.smooth.add (((j.mul Y).add (l.mul X)).div base pos)
  have eq : Q 0 = z := by unfold Q; rw [h.start,k.start,first,second,rebuild_original nz]
  have vel : Vel Q (Q 0) (left.choose,right.choose) := ⟨left.choose_spec,right.choose_spec⟩
  rw [eq] at vel
  exact ⟨_,vel⟩

end UltrametricPotentials.Moments.Vary
