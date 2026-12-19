import NetPaths
import NetThreshold

/-! Draft 21, Section 1. An edge of *any* minimum tree is eligible.
Lists retain the actual attachment choices. A second proof covers arbitrary
minimum spanning edge sets, even if given without an attachment order. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Network
open Finset
variable {n : ℕ} {p : Sites n} {b : Table n} {i j : Fin n}
  {A : Group n} {L : ℝ} {es : List (Fin n × Fin n)} {F : Finset (Fin n × Fin n)}

theorem Record.tight (hp : Function.Injective p) (hb : IsBottleneck p b)
    (tr : Record (siteDist p) A L es) (eq : L = heightSum b A) :
    ∀ e ∈ es, Eligible p b e.1 e.2 := by
  have u := hb.toUltra hp
  induction tr with
  | one => simp
  | @grow S l xs x y pre hx hy ih =>
    obtain ⟨k,hk,minimal⟩ := exists_min_image S (fun z => b z y) ⟨x,hx⟩
    have old := tree_lower u (direct_le hb) (records.mpr ⟨_,pre⟩)
    have lo := minimal x hx
    have upper := direct_le hb x y
    rw [height_insert u hk minimal] at eq
    intro e he
    rcases List.mem_cons.mp he with rfl | m
    · exact (eligible_iff_length hb).mpr
        ⟨fun e : x = y => hy (e ▸ hx), show siteDist p x y = b x y by linarith only [old,lo,upper,eq]⟩
    · exact ih (by linarith only [old,lo,upper,eq]) _ m

theorem mst_record_eligible (hp : Function.Injective p) (hb : IsBottleneck p b)
    (tr : Record (siteDist p) univ (M p) es) (h : (i,j) ∈ es ∨ (j,i) ∈ es) :
    Eligible p b i j := by
  have sound := tr.tight hp hb (plane_mst hp hb (Nat.zero_le i.val |>.trans_lt i.isLt))
  exact h.elim (fun e => sound _ e) (fun e => Eligible.reverse (sound _ e) hb)

/-- The edge-set formulation uses the ordinary Euclidean minimum of Section 7.
The two orientations describe the same incidence. -/
def IsMST (p : Sites n) (F : Finset (Fin n × Fin n)) : Prop :=
  Spans univ F ∧ F.card + 1 = n ∧ length (siteDist p) F = M p

def HasEdge (F : Finset (Fin n × Fin n)) (i j : Fin n) : Prop :=
  (i,j) ∈ F ∨ (j,i) ∈ F

/-- Allow even redundant zero loops in F. The conclusion is for a distinct pair. -/
theorem minimum_spanning_edge (hp : Function.Injective p) (hb : IsBottleneck p b)
    (sp : Spans univ F) (cost : length (siteDist p) F = M p)
    (ne : i ≠ j) (h : (i,j) ∈ F) : Eligible p b i j := by
  have u := hb.toUltra hp
  have hn : 0 < n := Nat.zero_le i.val |>.trans_lt i.isLt
  obtain ⟨U,l,sub,t,le⟩ := sp.prune (d := b) ⟨i,mem_univ _⟩ u.symm u.nonneg
  have all : U = univ := eq_univ_of_forall fun x => sub (mem_univ x)
  subst U
  have low : heightSum b univ ≤ length b F :=
    (tree_lower u (fun _ _ => le_rfl) t).trans le
  refine (eligible_iff_length hb).mpr ⟨ne, le_antisymm ?_ (direct_le hb i j)⟩
  by_contra! bad
  have strict : length b F < length (siteDist p) F :=
    sum_lt_sum (fun e _ => direct_le hb e.1 e.2) ⟨(i,j),h,bad⟩
  rw [cost,M,plane_mst hp hb hn] at strict
  exact (not_lt.mpr low) strict

theorem mst_edge_eligible (hp : Function.Injective p) (hb : IsBottleneck p b)
    (t : IsMST p F) (ne : i ≠ j) (h : HasEdge F i j) : Eligible p b i j := by
  rcases h with h|h
  · exact minimum_spanning_edge hp hb t.1 t.2.2 ne h
  · exact (minimum_spanning_edge hp hb t.1 t.2.2 ne.symm h).reverse hb

end UltrametricPotentials.Network
