import NetLevels
/-! Finite weighted networks. Edges are stored in either orientation.
A tree is built starting at any vertex and attaching one fresh vertex at a time. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace UltrametricPotentials.Network
open Finset
open scoped Classical
variable {n m : ℕ} {b : Table n} {i j k : Fin n} {r : ℝ}

variable {X : Type*} [DecidableEq X] {d : X → X → ℝ} {T S : Finset X} {L : ℝ}

inductive Tree (d : X → X → ℝ) : Finset X → ℝ → Prop
| one (x : X) : Tree d {x} 0
| grow {A : Finset X} {l : ℝ} (x y : X) (t : Tree d A l)
    (hx : x ∈ A) (hy : y ∉ A) : Tree d (insert y A) (l + d x y)

theorem Tree.some (t : Tree d S L) : S.Nonempty := by
  cases t with
  | one => exact singleton_nonempty _
  | grow => exact insert_nonempty _ _

def mst (d : X → X → ℝ) (T : Finset X) := sInf {l | Tree d T l}

def length (d : X → X → ℝ) (E : Finset (X × X)) := ∑ e ∈ E, d e.1 e.2

/-- Every cut separating two required points is crossed. Auxiliary
vertices are arbitrary points of X. Unused edges are allowed. -/
def Spans (T : Finset X) (E : Finset (X × X)) : Prop :=
  ∀ A : Finset X, (∃ x ∈ T, x ∈ A) → ¬T ⊆ A →
    ∃ e ∈ E, (e.1 ∈ A ∧ e.2 ∉ A) ∨ (e.2 ∈ A ∧ e.1 ∉ A)

def steiner (d : X → X → ℝ) (T : Finset X) :=
  sInf {l | ∃ E, Spans T E ∧ l = length d E}

omit [DecidableEq X] in
theorem Spans.mono {E : Finset (X × X)} (h : Spans T E) (s : S ⊆ T) : Spans S E :=
  fun A ⟨x,hx,a⟩ no => h A ⟨x,s hx,a⟩ (fun e => no (s.trans e))

omit [DecidableEq X] in
theorem steiner_lower {c : ℝ} (h : ∀ E, Spans T E → c ≤ length d E) :
    c ≤ steiner d T := by
  have su : Spans T (T ×ˢ T) := by
    rintro A ⟨x,hx,xa⟩ no
    obtain ⟨y,hy,ya⟩ := not_subset.mp no
    exact ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,Or.inl ⟨xa,ya⟩⟩
  apply le_csInf
  · exact ⟨_,_,su,rfl⟩
  rintro l ⟨E,he,rfl⟩
  exact h E he

/-- The stronger invariant allows the initial set S to have already been reached. -/
theorem sweep (sym : ∀ x y, d x y = d y x) (nn : ∀ x y, 0 ≤ d x y)
    {E : Finset (X × X)} (start : Tree d S L)
    (exit : ∀ A : Finset X, S ⊆ A → ¬ T ⊆ A →
      ∃ e ∈ E, (e.1 ∈ A ∧ e.2 ∉ A) ∨ (e.2 ∈ A ∧ e.1 ∉ A)) :
    ∃ U l, T ⊆ U ∧ Tree d U l ∧ l ≤ L + length d E := by
  induction E using Finset.strongInductionOn generalizing S L with
  | _ E ih =>
    by_cases done : T ⊆ S
    · exact ⟨S,L,done,start,le_add_of_nonneg_right (sum_nonneg fun _ _ => nn _ _)⟩
    obtain ⟨e,he,a⟩ := exit S (Subset.refl _) done
    obtain ⟨x,y,hx,hy,eq,hd⟩ : ∃ x y, x ∈ S ∧ y ∉ S ∧
        (e = (x,y) ∨ e = (y,x)) ∧ d x y = d e.1 e.2 := by
      rcases a with a|a
      · exact ⟨_,_,a.1,a.2,Or.inl rfl,rfl⟩
      · exact ⟨_,_,a.1,a.2,Or.inr rfl,sym _ _⟩
    have step := Tree.grow x y start hx hy
    have next : ∀ A : Finset X, insert y S ⊆ A → ¬ T ⊆ A →
        ∃ f ∈ E.erase e, (f.1 ∈ A ∧ f.2 ∉ A) ∨ (f.2 ∈ A ∧ f.1 ∉ A) := by
      intro A h no
      obtain ⟨f,hf,q⟩ := exit A ((subset_insert _ _).trans h) no
      have xa := h (mem_insert_of_mem hx)
      have ya := h (mem_insert_self _ _)
      refine ⟨f,mem_erase.mpr ⟨?_,hf⟩,q⟩
      rintro rfl
      rcases eq with eq|eq <;> simp [eq,xa,ya] at q
    obtain ⟨U,l,s,t,le⟩ := ih _ (erase_ssubset he) step next
    refine ⟨U,l,s,t,le.trans_eq ?_⟩
    unfold length
    rw [hd,add_assoc,add_sum_erase _ (fun a : X × X => d a.1 a.2) he]

theorem Spans.prune {E : Finset (X × X)} (h : Spans T E) (ne : T.Nonempty)
    (sym : ∀ x y, d x y = d y x) (nn : ∀ x y, 0 ≤ d x y) :
    ∃ U l, T ⊆ U ∧ Tree d U l ∧ l ≤ length d E := by
  obtain ⟨x,hx⟩ := ne
  simpa only [zero_add] using sweep sym nn (T := T) (E := E) (Tree.one x)
    (fun A s => h A ⟨x,hx,s (mem_singleton_self _)⟩)

end UltrametricPotentials.Network
