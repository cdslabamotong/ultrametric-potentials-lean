import CompactPresentations

/-!
# Limits after fixing a triangulation
The same subsequence works for all distance evaluations on the abstract disk.
-/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Present
open Finset Collapse Vary Perturb Topology Filter
open scoped Classical
variable {n l i j k r : ℕ} {K L : Faces} {p q : Config} {b cap w : Moments.Table}

theorem fixed_subsequence {z : ℕ → Presentation n} (h : ∀ a, z a ∈ family n b cap) :
    ∃ (T : Pattern n) (p : Config) (φ : ℕ → ℕ), p ∈ slice T b cap ∧ StrictMono φ ∧
      (∀ a, (z (φ a)).1 = T) ∧ Tendsto (fun a => (z (φ a)).2) atTop (𝓝 p) := by
  obtain ⟨⟨T,p⟩,hp,f,hf,ht⟩ := (section_5_1_compact n b cap).tendsto_subseq h
  have hs : ({T} : Set (Pattern n)) ∈ 𝓝 T := (isOpen_discrete _).mem_nhds rfl
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.fst_nhds.eventually hs)
  have shift : StrictMono (fun a : ℕ => N+a) := fun _ _ h => Nat.add_lt_add_left h _
  exact ⟨T,p,fun a => f (N+a),hp,hf.comp shift,fun a => hN _ (Nat.le_add_right _ _),
    ht.snd_nhds.comp shift.tendsto_atTop⟩

theorem subsequence_uniform {z : ℕ → Presentation n} (h : ∀ a, z a ∈ family n b cap) :
    ∃ (T : Pattern n) (p : Config) (φ : ℕ → ℕ), p ∈ slice T b cap ∧ StrictMono φ ∧
      (∀ a, (z (φ a)).1 = T) ∧ Tendsto (fun a => (z (φ a)).2) atTop (𝓝 p) ∧
      TendstoUniformly (fun a xy => diskDist T.faces n (z (φ a)).2 xy.1 xy.2)
        (fun xy : Point T.faces × Point T.faces => diskDist T.faces n p xy.1 xy.2) atTop := by
  obtain ⟨T,p,φ,hp,hφ,fixed,ht⟩ := fixed_subsequence h
  exact ⟨T,p,φ,hp,hφ,fixed,ht,disk_uniform_limit T.boundary
    (fun i _ => (tendsto_pi_nhds.mp ht i))⟩

/-- All squared distances, one entry for each unordered pair. -/
def squares (z : Presentation n) (ij : ↥(pairs n)) : ℝ :=
  table z ij.val.1 ij.val.2 ^ 2

theorem squares_continuous (n : ℕ) : Continuous (squares (n:=n)) := by
  apply continuous_pi
  intro ij
  obtain ⟨lt,le⟩ := mem_pairs.mp ij.property
  exact (entry_continuous (lt.le.trans le) le).pow 2

theorem squares_compact (n : ℕ) (b cap : Moments.Table) :
    IsCompact (squares '' family n b cap) :=
  (section_5_1_compact n b cap).image (squares_continuous n)

end UltrametricPotentials.Moments.Present
