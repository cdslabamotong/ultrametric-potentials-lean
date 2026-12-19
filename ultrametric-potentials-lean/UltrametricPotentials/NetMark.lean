import NetPlane
/-! The two independent contact assignments for a point of an eligible edge. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace UltrametricPotentials.Network
open Finset
open scoped Classical
variable {n m : ℕ} {b : Table n} {i j k : Fin n} {r : ℝ}

variable {p : Sites n} {v w : Fin n} {φ : Coordinates n}

def others (v : Fin n) : Group n := ({v} : Group n)ᶜ
def delta (p : Sites n) (v : Fin n) : ℝ :=
  sInf ((siteDist p v) '' (↑(others v) : Set (Fin n)))

theorem closest (hb : IsBottleneck p b) (ne : (others v).Nonempty) :
    ∃ w ∈ others v, siteDist p v w = delta p v ∧
      nearest b v (others v) ne = delta p v ∧ b v w = delta p v := by
  obtain ⟨w,hw,m⟩ := exists_min_image (others v) (siteDist p v) ne
  have a : IsLeast ((siteDist p v) '' (↑(others v) : Set (Fin n))) (siteDist p v w) := by
    refine ⟨⟨w,hw,rfl⟩,?_⟩
    rintro _ ⟨k,hk,rfl⟩
    exact m k hk
  have le : siteDist p v w ≤ nearest b v (others v) ne := by
    obtain ⟨j,hj,e⟩ := nearest_mem b v ne
    obtain ⟨i,k,hi,hk,step⟩ := EligibleGraph.exit_step (P := fun x => x = v)
      (hb.attained v j) rfl (by simpa [others] using hj)
    subst i
    have h := euclidean_spec (p v) (p k)
    rw [← e]
    exact (m k (by simpa [others] using hk)).trans
      ((sq_le_sq₀ h.1 (hb.nonneg v j)).mp (h.2.le.trans step))
  have ge := nearest_le b v ne hw
  have q := direct_le hb v w
  unfold delta
  rw [a.csInf_eq]
  exact ⟨w,hw,rfl,le_antisymm (ge.trans q) le,le_antisymm q (le.trans ge)⟩

theorem single_charge (u : PositiveUltra b) (ne : (others v).Nonempty) (hi : i ≠ v) :
    charge b {v} i = -(b v i + nearest b v (others v) ne)/2 := by
  let D : Cut n := ⟨{v},singleton_nonempty _,ne⟩
  obtain ⟨c,hc⟩ := offset u D
  have a := hc i
  have z := hc v
  have inside : v ∈ D.side := mem_singleton_self _
  have outside : i ∉ D.side := fun h => hi (mem_singleton.mp h)
  rw [signed_in b inside] at z
  rw [signed_out b outside] at a
  have eq : nearest b i D.side D.inside = b v i := by
    obtain ⟨k,hk,e⟩ := nearest_mem b i D.inside
    rw [← e,show k = v from mem_singleton.mp hk,u.symm]
  rw [eq] at a
  change charge b {v} i = _ at a
  change charge b {v} v = nearest b v (others v) ne / 2 + c at z
  rw [zero_inside] at z
  linarith only [a,z]

def marked (p : Sites n) (v : Fin n) (z : Plane) :=
  insert z ((others v).image p)

theorem move_one (hn : 2 ≤ n) (hp : Function.Injective p)
    (hb : IsBottleneck p b) (hf : IsExtension p b φ)
    (v : Fin n) (x : Plane) (E : Finset (Plane × Plane))
    (sp : Spans (marked p v x) E) :
    M p + mix b id φ {v} x ≤ K * length euclidean E := by
  let a : Sites n := fun k => if k = v then x else p k
  have s : univ.image a ⊆ marked p v x := by
    intro z hz
    obtain ⟨k,_,rfl⟩ := mem_image.mp hz
    by_cases h : k = v
    · simp [a,h,marked]
    rw [show a k = p k from if_neg h]
    exact mem_insert_of_mem (mem_image_of_mem p (by simpa [others] using h : k ∈ others v))
  have e := planar_contact hn hp hb hf univ ⟨v,mem_univ _⟩ a (fun k => {k})
    (singleton_cover n) E (sp.mono s)
  rw [sum_eq_single v] at e
  · simpa only [a,if_true,M] using e
  · intro k _ neq
    rw [show a k = p k from if_neg neq,mix_vertex b id (funext (hf.at_site k))]
    exact zero_inside b k
  · simp

theorem fraction (x y : Plane) {t : ℝ} (ht : t ≤ 1) :
    euclidean (interpolate x y t) y = (1-t)*euclidean x y := by
  apply (sq_eq_sq₀ (e_nonneg _ _) (mul_nonneg (sub_nonneg.mpr ht) (e_nonneg _ _))).mp
  rw [(euclidean_spec _ _).2,mul_pow,(euclidean_spec _ _).2]
  simpa [interpolate] using Collinear.scale_distance x y t 1

/-- Equation (7.6), including both endpoints. -/
theorem marked_edge (hn : 2 ≤ n) (hp : Function.Injective p)
    (hb : IsBottleneck p b) (e : Eligible p b i v)
    {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    let z := interpolate (p i) (p v) t
    let d := siteDist p i v
    let δ := delta p v
    Real.sqrt 3 / 2 * (M p - min δ (euclidean z (p v) * (d + δ) / (2*d))) ≤
      steiner euclidean (marked p v z) := by
  intro z d δ
  have u := hb.toUltra hp
  have ne : (others v).Nonempty := ⟨i,by simpa [others] using e.1⟩
  obtain ⟨w,hw,_,hδ,hbδ⟩ := closest hb ne
  obtain ⟨f,hf⟩ := theorem11_fixed hn hp hb
  have dep : d = b i v := ((eligible_iff_length hb).mp e).2
  have dp : 0 < d := dep.symm ▸ u.pos e.1
  have h1 : mix b id f {v} z = -(euclidean z (p v) * (d + δ) / (2*d)) := by
    rw [mix_trace b id (hf.on_segment i v e t lo hi)]
    simp only [id_eq,zero_inside,single_charge u ne e.1,hδ,u.symm v i,← dep]
    have he : euclidean z (p v) = (1-t)*d := fraction _ _ hi
    rw [he]
    dsimp only [δ]
    field_simp
    ring
  have h2 : mix b id f {v} (p w) = -δ := by
    rw [mix_vertex b id (funext (hf.at_site w))]
    change charge b {v} w = -delta p v
    rw [single_charge u ne (by simpa [others] using hw),hδ,hbδ]
    ring
  apply steiner_lower
  intro E sp
  have sub : marked p v (p w) ⊆ marked p v z :=
    insert_subset (mem_insert_of_mem (mem_image_of_mem _ hw)) (subset_insert _ _)
  have l := move_one hn hp hb hf v z E sp
  have r := move_one hn hp hb hf v (p w) E (sp.mono sub)
  rw [h1,← sub_eq_add_neg] at l
  rw [h2,← sub_eq_add_neg] at r
  apply normalize
  rcases min_choice δ (euclidean z (p v) * (d + δ) / (2*d)) with h|h
  · rw [h]; exact r
  rw [h]; exact l

end UltrametricPotentials.Network
