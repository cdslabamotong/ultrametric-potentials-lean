import MSTExamples
import SectionSeven
import CutCombinations
import SeparateExtensions

/-! End-to-end consequences. The witnesses are common to every minimum
tree, segment parameter and signed cut, including when lengths are tied. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Network
variable {n : ℕ} {p : Sites n} {i j : Fin n}

theorem mst_iff_no_shorter_chain (hp : Function.Injective p) (ne : i ≠ j) :
    (∃ F, IsMST p F ∧ HasEdge F i j) ↔
      ¬ Relation.ReflTransGen (fun u v => distSq (p u) (p v) < distSq (p i) (p j)) i j := by
  obtain ⟨b,hb⟩ := exists_bottleneck p
  rw [← eligible_iff_some_mst hp hb, hb.eligible_iff ne]

theorem theorem11_mst (hn : 2 ≤ n) (hp : Function.Injective p) :
    ∃ b, IsBottleneck p b ∧ ∃ φ : Coordinates n, IsExtension p b φ ∧
      (∀ F, IsMST p F → ∀ i j, HasEdge F i j →
        ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ k,
          φ (interpolate (p i) (p j) t) k = (1-t)*vertex i k + t*vertex j k) ∧
      (∀ (D : Cut n) (x y : Plane),
        |potential b φ D x - potential b φ D y| ≤ (2 / Real.sqrt 3) * euclidean x y) := by
  obtain ⟨b,hb,φ,h⟩ := theorem11 n hn p hp
  exact ⟨b,hb,φ,h,fun _ tr i j e t ht =>
    h.on_segment i j (every_mst_edge hp hb tr e) t ht.1 ht.2, h.ordinary_cut⟩

theorem sharp_mst_approximation :
    (∀ (m : ℕ), 2 ≤ m → ∀ q : Sites m, Function.Injective q → M q ≤ K * S q) ∧
    M triangle = K * S triangle := by
  have pos : 0 < Real.sqrt 3 := by positivity
  constructor
  · intro m hm q hq
    have h := mul_le_mul_of_nonneg_left (gilbert_pollak hm q hq) Kpos.le
    have inv : K * (Real.sqrt 3 / 2) = 1 := by unfold K; field_simp
    rwa [← mul_assoc, inv, one_mul] at h
  rw [sharp.1, sharp.2, K, div_mul_cancel₀ _ pos.ne']

end UltrametricPotentials.Network
