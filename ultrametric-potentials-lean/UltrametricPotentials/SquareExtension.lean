import SquareEstimate

/-! A global field obtained by projecting onto the square. The improved
bound is exact for this particular field. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace UltrametricPotentials.SquareMixture
open EligibleExamples Hull Moments.Flip Finset
variable {b : Table 4}

theorem traces (hb : IsBottleneck square b) (i j : Fin 4) (e : Eligible square b i j)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    mix (interpolate (square i) (square j) t) = lineWeights i j t := by
  have l := ht.1
  have h := ht.2
  have side : distSq (square i) (square j) = 1 := by rw [e.2,bottlenecks hb i j e.1,one_pow]
  have m : max 0 (t-1) = 0 := max_eq_left (by linarith)
  have g : max 0 (1-t-1) = 0 := max_eq_left (by linarith)
  have a : max 0 (t+1-1) = t := by rw [add_sub_cancel_right,max_eq_right l]
  have c : max 0 (1+t-1) = t := by rw [add_comm 1,add_sub_cancel_right,max_eq_right l]
  have f : max 0 (1-t+1-1) = 1-t := by rw [add_sub_cancel_right,max_eq_right (by linarith : 0 ≤ 1-t)]
  have k : max 0 (1+(1-t)-1) = 1-t := by rw [add_comm 1,f]
  have r : 0 ≤ 1-t := by linarith
  have s : 1-t ≤ 1 := by linarith
  fin_cases i <;> fin_cases j <;> norm_num [square,distSq,three] at side <;>
    funext z <;> fin_cases z <;>
    simp [mix,plus,minus,bary,interpolate,square,three,lineWeights,vertex,
      min_eq_left l,min_eq_right l,min_eq_left h,min_eq_right h,min_eq_left r,
      min_eq_right r,min_eq_left s,min_eq_right s,m,g,a,c,f,k,l,max_eq_left (neg_nonpos.mpr l),max_eq_right l,max_eq_right r]

theorem better : Real.sqrt 5/2 < 2/Real.sqrt 3 := by
  rw [lt_div_iff₀ (by positivity : 0 < Real.sqrt 3)]
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
  rw [mul_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num

theorem on_hull (hb : IsBottleneck square b) : OnHull square b mix := by
  refine ⟨?_,fun x _ => total x,?_,traces hb,?_⟩
  · intro x hx k
    exact div_nonneg (add_nonneg ((probability x hx).1.1 k) ((probability x hx).2.1 k))
      (by norm_num)
  · intro i
    funext j
    fin_cases i <;> fin_cases j <;> norm_num [mix,plus,minus,bary,square,three,vertex]
  intro x _ y _
  exact (improved_bound hb x y).trans
    (mul_le_mul_of_nonneg_right better.le (euclidean_spec x y).1)

def field := mix ∘ projectHull square (by decide)

theorem extension (hb : IsBottleneck square b) :
    IsExtension square b field ∧ (∀ i, field (1/2,1/2) i = 1/4) ∧
    ∀ x y, cutNorm b (field x - field y) ≤ Real.sqrt 5/2 * euclidean x y := by
  have q := hull_retraction square (by decide)
  refine ⟨(on_hull hb).extend (by decide) (hb.toUltra square_inj) q,?_,?_⟩
  · have mem : ((1/2,1/2) : Plane) ∈ region square := by
      convert edge_mem square 0 2 (r:=1/2) (by constructor <;> norm_num) using 1
      ext <;> norm_num [interpolate,square]
    simp only [field,Function.comp_apply,q.fixes _ mem]
    exact center.2.2
  intro x y
  exact (improved_bound hb _ _).trans
    (mul_le_mul_of_nonneg_left (project_distance square (by decide) x y) (by positivity))

theorem attained (hb : IsBottleneck square b) :
    let x : Plane := (0,0)
    let y : Plane := (1/4,1/8)
    0 < euclidean x y ∧ cutNorm b (field x - field y) = Real.sqrt 5/2 * euclidean x y := by
  intro x y
  have hx : x ∈ region square := by simpa [x,square] using site_mem square 0
  have hy : y ∈ region square := by
    have h := edge_mem square 1 2 (r:=1/2) (by constructor <;> norm_num)
    have m := between hx h (EligibleGraph.mem_segment_iff.mpr
      ⟨1/4,by constructor <;> norm_num,rfl⟩)
    convert m using 1
    ext <;> norm_num [x,y,square,interpolate]
  have eq : euclidean x y = Real.sqrt 5/8 := by
    apply (sq_eq_sq₀ (euclidean_spec x y).1 (by positivity)).mp
    rw [(euclidean_spec x y).2,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    norm_num [distSq,x,y]
  have q := hull_retraction square (by decide)
  simp only [field,Function.comp_apply,q.fixes _ hx,q.fixes _ hy,eq,cut_formula hb]
  refine ⟨by positivity,?_⟩
  have r : Real.sqrt 5/2*(Real.sqrt 5/8) = 5/16 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  rw [r]
  simp [Fin.sum_univ_four,mix,plus,minus,bary,x,y]
  norm_num [abs_of_pos, abs_of_nonneg]

end UltrametricPotentials.SquareMixture
