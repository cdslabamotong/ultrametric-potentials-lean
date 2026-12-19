import NetMST
/-! The threshold edge count for ANY minimum tree, keeping the edge list
of every possible leaf-attachment order. No genericity of distances. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace UltrametricPotentials.Network
open Finset
open scoped Classical
variable {n m : ℕ} {b : Table n} {i j k : Fin n} {r : ℝ}

variable {d : Table n} {A : Group n} {L : ℝ} {es : List (Fin n × Fin n)}

inductive Record (d : Table n) : Group n → ℝ → List (Fin n × Fin n) → Prop
| one (i : Fin n) : Record d {i} 0 []
| grow {A l es} (x y : Fin n) (t : Record d A l es)
    (m : x ∈ A) (o : y ∉ A) : Record d (insert y A) (l + d x y) ((x,y)::es)

theorem records : Tree d A L ↔ ∃ es, Record d A L es := by
  constructor
  · intro t
    induction t with
    | one => exact ⟨_,.one _⟩
    | grow x y _ m o ih =>
      obtain ⟨_,q⟩ := ih
      exact ⟨_,.grow x y q m o⟩
  rintro ⟨_,t⟩
  induction t with
  | one => exact .one _
  | grow x y _ m o ih => exact .grow x y ih m o

def closedCell (b : Table n) (t : ℝ) (i : Fin n) := univ.filter fun j => b i j ≤ t

theorem closed_same (u : PositiveUltra b) (t : ℝ) (ht : 0 ≤ t) (i j : Fin n) :
    closedCell b t i = closedCell b t j ↔ b i j ≤ t := by
  constructor
  · intro e
    have h : j ∈ closedCell b t j := mem_filter.mpr ⟨mem_univ _,(u.diag _).le.trans ht⟩
    rw [← e] at h
    exact (mem_filter.mp h).2
  intro h
  ext k
  simp only [closedCell,mem_filter,mem_univ,true_and]
  exact ⟨fun a => (u.tri j i k).trans (max_le ((u.symm j i).le.trans h) a),
    fun a => (u.tri i j k).trans (max_le h a)⟩

theorem record_threshold (u : PositiveUltra b) (dom : ∀ i j, b i j ≤ d i j)
    (t : ℝ) (ht : 0 ≤ t) (tr : Record d A L es) (e : L = heightSum b A) :
    (es.filter (fun a => decide (t < d a.1 a.2))).length + 1 =
      (A.image (closedCell b t)).card := by
  induction tr with
  | one => simp
  | @grow A l es x y pre hx _ ih =>
    obtain ⟨i,hi,m⟩ := exists_min_image A (fun k => b k y) ⟨x,hx⟩
    have old := tree_lower u dom (records.mpr ⟨_,pre⟩)
    have bound := (m x hx).trans (dom x y)
    rw [height_insert u hi m] at e
    have recEq := ih (by linarith only [old,bound,e])
    have eq : d x y = b i y := by linarith only [old,bound,e]
    rw [image_insert]
    by_cases a : t < d x y
    · have out : closedCell b t y ∉ A.image (closedCell b t) := by
        intro h
        obtain ⟨k,hk,ee⟩ := mem_image.mp h
        exact not_le.mpr a (eq.le.trans ((m k hk).trans ((closed_same u t ht _ _).mp ee)))
      simp [List.filter_cons,a,card_insert_of_not_mem out,recEq]
    have h : closedCell b t y ∈ A.image (closedCell b t) :=
      mem_image.mpr ⟨i,hi,(closed_same u t ht i y).mpr (eq.symm.le.trans (le_of_not_gt a))⟩
    simp [List.filter_cons,a,insert_eq_of_mem h,recEq]

theorem mst_threshold {p : Sites n} (hp : Function.Injective p) (hb : IsBottleneck p b)
    (t : ℝ) (ht : 0 ≤ t) (tr : Record (siteDist p) univ (mst (siteDist p) univ) es) :
    (es.filter (fun a => decide (t < siteDist p a.1 a.2))).length + 1 =
      (univ.image (fun i => univ.filter (fun j => Reach p (t^2) i j))).card := by
  have eq : (fun i => univ.filter (fun j => Reach p (t^2) i j)) = closedCell b t := by
    funext i
    ext j
    simp only [closedCell,mem_filter,← hb.threshold i j _ (sq_nonneg t),
      sq_le_sq₀ (hb.nonneg i j) ht]
  obtain ⟨i,_⟩ := (records.mpr ⟨_,tr⟩).some
  rw [eq]
  exact record_threshold (hb.toUltra hp) (direct_le hb) t ht tr
    (plane_mst hp hb (Nat.zero_le i.val |>.trans_lt i.isLt))

end UltrametricPotentials.Network
