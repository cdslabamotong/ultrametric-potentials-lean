import NetMST
import NetContact
import Theorem11Proof
/-! Theorem 1.1 implies the contact inequality and the planar Steiner bound. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace UltrametricPotentials.Network
open Finset
open scoped Classical
variable {n m : ℕ} {b : Table n} {i j k : Fin n} {r : ℝ}

variable {p : Sites n} {φ : Coordinates n} {c : Table m} {q : Sites m}

theorem e_nonneg (x y : Plane) : 0 ≤ euclidean x y := (euclidean_spec x y).1
theorem e_symm (x y : Plane) : euclidean x y = euclidean y x :=
  (sq_eq_sq₀ (e_nonneg _ _) (e_nonneg _ _)).mp
    ((euclidean_spec x y).2.trans ((distSq_comm x y).trans (euclidean_spec y x).2.symm))

theorem restriction (u : PositiveUltra b) (ι : Fin m → Fin n)
    (dom : ∀ i j, b (ι i) (ι j) ≤ siteDist q i j)
    (hb : IsBottleneck q c) (i j : Fin m) : b (ι i) (ι j) ≤ c i j := by
  have aux : ∀ a, Reach q (c i j ^ 2) i a → b (ι i) (ι a) ≤ c i j := by
    intro a path
    induction path with
    | refl => rw [u.diag]; exact hb.nonneg _ _
    | @tail x y _ step ih =>
      have e := euclidean_spec (q x) (q y)
      exact (u.tri _ (ι x) _).trans (max_le ih ((dom x y).trans
        ((sq_le_sq₀ e.1 (hb.nonneg i j)).mp (e.2.le.trans step))))
  exact aux _ (hb.attained i j)

theorem restricted_law (u : PositiveUltra b) (ι : Fin m → Fin n)
    (dom : ∀ i j, b (ι i) (ι j) ≤ siteDist q i j)
    (hm : 2 ≤ m) (hp : Function.Injective q) (hb : IsBottleneck q c)
    {f : Coordinates m} (hf : IsExtension q c f) :
    Law euclidean (heightSum b univ) (mix b ι f) ∧
    ∀ i j, i ≠ j → b (ι i) (ι j) = siteDist q i j → Eligible q c i j := by
  have le := restriction u ι dom hb
  refine ⟨norm_law hm (hb.toUltra hp) u le e_nonneg hf.nonneg hf.sum_one
    ((simultaneous_iff_norm hm c f K).mp hf.ordinary_cut),?_⟩
  intro i j ne tight
  exact (eligible_iff_length hb).mpr ⟨ne,le_antisymm (tight.symm.le.trans (le i j)) (direct_le hb i j)⟩

theorem one_placed (u : PositiveUltra b) (i : Fin n) :
    Law euclidean (heightSum b univ) (fun A _ => charge b A i) :=
  ⟨fun _ => charge_empty _ _,fun _ => charge_all u i,fun A B _ => charge_branch b A B i,
    fun _ x y => by rw [sub_self]; exact mul_nonneg Kpos.le (e_nonneg x y)⟩

theorem planar_law (hn : 2 ≤ n) (hp : Function.Injective p)
    (hb : IsBottleneck p b) (hf : IsExtension p b φ) :
    Law euclidean (mst (siteDist p) univ) (mix b id φ) := by
  rw [plane_mst hp hb (by omega)]
  exact (restricted_law (hb.toUltra hp) id (direct_le hb) hn hp hb hf).1

theorem planar_contact {Y : Type*} (hn : 2 ≤ n) (hp : Function.Injective p)
    (hb : IsBottleneck p b) (hf : IsExtension p b φ)
    (I : Finset Y) (ne : I.Nonempty) (a : Y → Plane) (B : Y → Group n)
    (all : I.biUnion B = univ) (E : Finset (Plane × Plane))
    (sp : Spans (I.image a) E) :
    mst (siteDist p) univ + ∑ j ∈ I, mix b id φ (B j) (a j) ≤ K * length euclidean E :=
  contact (planar_law hn hp hb hf) e_symm e_nonneg I ne a B all E sp

def M (p : Sites n) := mst (siteDist p) univ
def S (p : Sites n) := steiner euclidean (univ.image p)

theorem singleton_cover (n : ℕ) :
    univ.biUnion (fun i : Fin n => ({i} : Group n)) = univ := by ext; simp

theorem network_bound (hn : 2 ≤ n) (hp : Function.Injective p)
    (E : Finset (Plane × Plane)) (sp : Spans (univ.image p) E) :
    Real.sqrt 3 / 2 * M p ≤ length euclidean E := by
  obtain ⟨b,hb,f,hf⟩ := theorem11 n hn p hp
  have h := planar_contact hn hp hb hf univ ⟨⟨0,by omega⟩,mem_univ _⟩ p
    (fun i => {i}) (singleton_cover n) E sp
  have e (i : Fin n) : mix b id f {i} (p i) = 0 :=
    (mix_vertex b id (funext (hf.at_site i)) {i}).trans (zero_inside b i)
  simp only [e,sum_const_zero,add_zero] at h
  exact normalize h

/-- Section 7.3, equation (7.4). The only inputs are the sites,
their distinctness and the cardinality bound. -/
theorem gilbert_pollak (hn : 2 ≤ n) (p : Sites n) (hp : Function.Injective p) :
    Real.sqrt 3 / 2 * M p ≤ S p :=
  steiner_lower (network_bound hn hp)

end UltrametricPotentials.Network
