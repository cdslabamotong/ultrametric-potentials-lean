import VertexVelocity
/-!
# Opening the boundary cycle at a nonflat corner

Each edge of an open chain is placed at its target length by a radial
rescaling. Its first-order velocity is unchanged when the requested
squared-length derivative already agrees.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Vary
open Filter Topology Perturb
variable {f g : ℝ → Plane} {a b u v : Plane} {m : ℝ}

def linearPath (b v : Plane) (t : ℝ) : Plane := (b.1+t*v.1,b.2+t*v.2)
theorem linear_vel (b v : Plane) : Vel (linearPath b v) b v := ⟨line _ _,line _ _⟩

def extend (f : ℝ → Plane) (a b v : Plane) (m t : ℝ) : Plane :=
  let x := linearPath b v t
  let r := Real.sqrt ((distSq a b + t*m)/distSq (f t) x)
  ((f t).1 + r*(x.1-(f t).1),(f t).2 + r*(x.2-(f t).2))

theorem stretch (a b : Plane) (r : ℝ) :
    distSq a (a.1+r*(b.1-a.1),a.2+r*(b.2-a.2)) = r^2*distSq a b := by
  simp only [distSq]; ring

theorem extend_length (hf : Vel f a u) (v : Plane) (m : ℝ) (hb : 0 < distSq a b) :
    ∀ᶠ t in 𝓝 (0:ℝ), distSq (f t) (extend f a b v m t) = distSq a b+t*m := by
  have k := hf.sq (linear_vel b v)
  have e := line (distSq a b) m
  apply ((stays_pos k.cont (k.at_zero.symm ▸ hb)).and
    (stays_pos e.cont (e.at_zero.symm ▸ hb))).mono
  intro t h
  dsimp only [extend]
  rw [stretch,Real.sq_sqrt (div_nonneg h.2.le h.1.le),div_mul_cancel₀ _ h.1.ne']

theorem extend_velocity (hf : Vel f a u) (v : Plane) (m : ℝ) (hb : 0 < distSq a b) :
    ∃ w, Vel (extend f a b v m) b w ∧ (ds a b u v = m → w = v) := by
  have h := linear_vel b v
  have ratio := (line (distSq a b) m).div (hf.sq h) hb
  rw [div_self hb.ne',one_mul] at ratio
  have r := ratio.sqrt zero_lt_one
  rw [Real.sqrt_one,mul_one] at r
  have L := hf.1.add (r.mul (h.1.sub hf.1))
  have R := hf.2.add (r.mul (h.2.sub hf.2))
  rw [one_mul,add_sub_cancel,one_mul] at L R
  refine ⟨(_,_),⟨L,R⟩,?_⟩
  intro eq
  rw [eq,sub_self,zero_div,zero_div]
  apply Prod.ext <;> dsimp only <;> ring

/-- If the two ends of an edge can move, the two equations at the
missing vertex determine its velocity uniquely at nonzero area. -/
theorem two_rows {z x y : Plane} (nz : area a b z ≠ 0)
    (one : ds a z u x = ds a z u y) (two : ds b z v x = ds b z v y) : x = y := by
  unfold ds at one two
  apply Prod.ext
  · apply mul_left_cancel₀ nz
    unfold area Tight.orient
    linarith only [congrArg (fun r => (z.2-b.2)*r) one,congrArg (fun r => (z.2-a.2)*r) two]
  · apply mul_left_cancel₀ nz
    unfold area Tight.orient
    linarith only [congrArg (fun r => (z.1-b.1)*r) one,congrArg (fun r => (z.1-a.1)*r) two]

theorem close_corner (hf : Vel f a u) (hg : Vel g b v) {z : Plane} (nz : area a b z ≠ 0)
    (l r : ℝ) :
    ∃ h w, Vel h z w ∧
      (∀ᶠ t in 𝓝 (0:ℝ), distSq (f t) (h t) = distSq a z+t*l ∧
        distSq (g t) (h t) = distSq b z+t*r) ∧
      ∀ y, ds a z u y = l → ds b z v y = r → w = y := by
  let L := fun t => distSq a z+t*l
  let R := fun t => distSq b z+t*r
  have left : Rate L (distSq a z) l := line _ _
  have right : Rate R (distSq b z) r := line _ _
  let h := fun t => rebuild (f t) (g t) (L t) (R t) (area a b z)
  obtain ⟨w,vel⟩ := triangle_velocity hf hg left.smooth right.smooth left.at_zero right.at_zero nz
  have near := stays_valid hf.cont hg.cont left.cont right.cont (x:=z)
    (by rw [hf.start,left.at_zero]) (by rw [hg.start,right.at_zero]) (by rw [hf.start,hg.start]; exact nz)
  have eq : ∀ᶠ t in 𝓝 (0:ℝ), distSq (f t) (h t) = L t ∧ distSq (g t) (h t) = R t :=
    near.mono fun _ k => rebuild_spec _ k.1 k.2.le
  refine ⟨h,w,vel,eq,?_⟩
  intro y a1 a2
  exact two_rows (u:=u) (v:=v) nz
    (((hf.sq vel).congr (g:=L) (eq.mono fun _ e => e.1)).unique left |>.trans a1.symm)
    (((hg.sq vel).congr (g:=R) (eq.mono fun _ e => e.2)).unique right |>.trans a2.symm)

end UltrametricPotentials.Moments.Vary
