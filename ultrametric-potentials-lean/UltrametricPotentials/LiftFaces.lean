import LiftCover

/-! Contact sets and their closed intersections. Includes all subfaces,
even when the two subfaces come from the same triangle. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Delaunay
open Moments EligibleGraph Finset
open scoped Classical

variable {n : ℕ} {p : Sites n} {h w : Fin n → ℝ} {i j k l : Fin n}
  {f g : Plane → ℝ} {X : Plane} {S T : Set (Fin n)}
open Filter Topology

/-- An exact contact set of an affine minorant. -/
def Exposed (p : Sites n) (w : Fin n → ℝ) (S : Set (Fin n)) : Prop :=
  ∃ f, Flat f ∧ Below p w f ∧ ∀ l, f (p l) = w l ↔ l ∈ S

theorem Lower.exposed (u : Lower p w i j k) (gen : Generic p w) :
    Exposed p w {i,j,k} := by
  refine ⟨_,flat_sheet _ _ _ _ _,u.2,fun l => ⟨?_,sheet_on u.1 w⟩⟩
  intro e
  by_contra no
  exact (gen.strict u.2 no).ne e

theorem Exposed.lower (u : Exposed p w S) (a : i ∈ S) (b : j ∈ S) (c : k ∈ S)
    (pos : 0 < area (p i) (p j) (p k)) : Lower p w i j k := by
  obtain ⟨f,d,h,v⟩ := u
  exact Lower.of_contacts d h pos ((v i).mpr a) ((v j).mpr b) ((v k).mpr c)

theorem small_tilt (p : Sites n) (w : Fin n → ℝ) (f g : Plane → ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, f (p i) < w i → f (p i) + t * g (p i) < w i := by
  have keep : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, f (p i) < w i → f (p i) + t * g (p i) < w i := by
    apply eventually_all.mpr
    intro i
    by_cases d : f (p i) < w i
    · have c : ContinuousAt (fun t : ℝ => f (p i) + t * g (p i)) 0 :=
        continuousAt_const.add (continuousAt_id.mul continuousAt_const)
      have h := c.eventually_lt (continuousAt_const (y := w i)) (by simpa using d)
      exact h.mono (fun _ h _ => h)
    exact Eventually.of_forall (fun _ u => (d u).elim)
  have a := keep.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  exact (Eventually.and eventually_mem_nhdsWithin a).exists

/-- Lower the unwanted vertices slightly, keeping the selected ones
fixed. This constructs a support with precisely the desired contacts. -/
theorem Lower.subface (u : Lower p w i j k) (gen : Generic p w)
    (sub : S ⊆ {i,j,k}) : Exposed p w S := by
  let d : Fin n → ℝ := fun l => if l ∈ S then 0 else -1
  let f := sheet p w i j k
  let g := sheet p d i j k
  obtain ⟨t,ht,keep⟩ := small_tilt p w f g
  have onS (l) (m : l ∈ S) : f (p l) + t * g (p l) = w l := by
    rw [show f (p l) = w l from sheet_on u.1 w (sub m),
      show g (p l) = d l from sheet_on u.1 d (sub m)]
    simp [d,m]
  have offS (l) (m : l ∉ S) : f (p l) + t * g (p l) < w l := by
    by_cases a : l ∈ ({i,j,k} : Set (Fin n))
    · rw [show f (p l) = w l from sheet_on u.1 w a,
        show g (p l) = d l from sheet_on u.1 d a]
      simp only [d,if_neg m]
      linarith
    exact keep l (gen.strict u.2 a)
  refine ⟨_,(flat_sheet p w i j k).tilt (flat_sheet p d i j k) t,?_,?_⟩
  · intro l
    by_cases m : l ∈ S
    · exact (onS l m).le
    exact (offS l m).le
  intro l
  exact ⟨fun e => by_contra fun m => (offS l m).ne e,onS l⟩

/-- Any two exposed cells meet precisely in their common face. -/
theorem Exposed.meet (u : Exposed p w S) (v : Exposed p w T) :
    cell p S ∩ cell p T = cell p (S ∩ T) := by
  refine Set.Subset.antisymm ?_
    (Set.subset_inter (cell_mono p Set.inter_subset_left) (cell_mono p Set.inter_subset_right))
  obtain ⟨f,ff,fb,fe⟩ := u
  obtain ⟨g,fg,gb,ge⟩ := v
  rintro x ⟨hx,hy⟩
  have cv : Convex ℝ (cell p (S ∩ T)) := convex_convexHull ℝ _
  have a : g x ≤ f x ∧ (g x = f x → x ∈ cell p (S ∩ T)) := by
    refine fg.compare ff cv ?_ hx
    rintro _ ⟨l,m,rfl⟩
    rw [(fe l).mpr m]
    exact ⟨gb l,fun eq => in_cell p ⟨m,(ge l).mp eq⟩⟩
  have b : f x ≤ g x ∧ (f x = g x → x ∈ cell p (S ∩ T)) := by
    refine ff.compare fg cv ?_ hy
    rintro _ ⟨l,m,rfl⟩
    rw [(ge l).mpr m]
    exact ⟨fb l,fun eq => in_cell p ⟨(fe l).mp eq,m⟩⟩
  exact a.2 (le_antisymm a.1 b.1)

end UltrametricPotentials.Delaunay
