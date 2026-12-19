import SplitCoordinates
/-! The numbered subdisks are homeomorphic to the two closed regions of the original material quotient. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Collapse Present Reduce Realize Finset
open scoped Classical
variable {n i j k l m r a b : ℕ} {M : Model n} {H : Pattern n} {p : Config}
  {A B C : Arm (Fin (n+1))} {L R : Faces} {I J : Finset ℕ}

variable {T : Pattern m} {P : Pattern (j-i)} {Q : Pattern (n+1-(j-i))}

structure Part (M : Model n) (a b : ℕ) (T : Pattern m) (A : Arm (Fin (n+1))) : Prop
    extends Piece n M.p a b T A where
  faces : onArc n a T.faces ⊆ M.pattern.faces

namespace Part
variable (s : Part M a b T A)

/-- The numbered positive child, with its own intrinsic metric. -/
abbrev child := s.toPiece.model

def embed (z : s.child.Space) : M.Space :=
  M.put (spread n a m (s.child.raw z))

theorem in_parent (z : s.child.Space) :
    spread n a m (s.child.raw z) ∈ domain M.pattern.faces := by
  obtain ⟨F,h,u⟩ := s.toPiece.spread_domain (s.child.raw_mem z)
  exact ⟨F,s.faces h,u⟩

theorem read_embed (z : s.child.Space) :
    M.raw (s.embed z) = spread n a m (s.child.raw z) := M.raw_put (s.in_parent z)

theorem injective : Function.Injective s.embed := by
  intro x y e
  have h := congrArg M.raw e
  rw [s.read_embed,s.read_embed] at h
  have g := congrArg (gather n a m) h
  rw [s.toPiece.gather_spread (s.child.raw_mem x),s.toPiece.gather_spread (s.child.raw_mem y)] at g
  exact s.child.raw_injective g

theorem range : Set.range s.embed = M.region (onArc n a T.faces) := by
  ext z
  constructor
  · rintro ⟨u,rfl⟩
    change M.raw (s.embed u) ∈ domain (onArc n a T.faces)
    rw [s.read_embed]
    exact s.toPiece.spread_domain (s.child.raw_mem u)
  intro h
  have g := s.toPiece.gather_domain h
  refine ⟨s.child.put (gather n a m (M.raw z)), M.raw_injective ?_⟩
  rw [s.read_embed,s.child.raw_put g]
  exact s.toPiece.spread_gather h

theorem continuous : Continuous s.embed := by
  have c : Continuous (fun z => (⟨spread n a m (s.child.raw z),s.in_parent z⟩ :
      Point M.pattern.faces)) :=
    ((spread_continuous n a m).comp s.child.raw_continuous).subtype_mk s.in_parent
  have e : s.embed = M.pattern.boundary.project M.p ∘
      (fun z => (⟨spread n a m (s.child.raw z),s.in_parent z⟩ : Point M.pattern.faces)) :=
    funext (fun z => projected _ _ (s.in_parent z))
  rw [e]
  exact M.project_continuous.comp c

include s in
theorem closed : IsClosed (M.region (onArc n a T.faces)) := by
  rw [← s.range]
  letI : CompactSpace s.child.Space := ⟨s.child.compact⟩
  exact (isCompact_range s.continuous).isClosed

def ontoRegion : s.child.Space → M.region (onArc n a T.faces) :=
  fun z => ⟨s.embed z, s.range ▸ Set.mem_range_self z⟩

theorem bijective : Function.Bijective s.ontoRegion := by
  refine ⟨fun _ _ e => s.injective (congrArg Subtype.val e),?_⟩
  rintro ⟨z,t⟩
  rw [← s.range] at t
  obtain ⟨x,h⟩ := t
  exact ⟨x,Subtype.ext h⟩

def homeo : s.child.Space ≃ₜ M.region (onArc n a T.faces) := by
  letI : CompactSpace s.child.Space := ⟨s.child.compact⟩
  let e := Equiv.ofBijective s.ontoRegion s.bijective
  have c : Continuous e := s.continuous.subtype_mk (fun z => (s.ontoRegion z).property)
  exact c.homeoOfEquivCompactToT2

theorem homeo_val (x : s.child.Space) : (s.homeo x).val = s.embed x := rfl

theorem develop (z : s.child.Space) : M.dev (s.embed z) = s.child.dev z := by
  rw [Model.dev,s.read_embed]
  exact s.toPiece.spread_position _

theorem mark (hk : k ≤ m) :
    s.embed (s.child.mark k) = M.mark (around n a k) := by
  rw [embed,s.child.raw_mark hk,s.toPiece.spread_corner hk]
  rfl

theorem on_tile (f : I ∈ T.faces) :
    s.embed '' s.child.tile I = M.tile (I.image (around n a)) := by
  ext z
  constructor
  · rintro ⟨u,h,rfl⟩
    change M.raw (s.embed u) ∈ simplex _
    rw [s.read_embed]
    exact s.toPiece.spread_simplex f h
  intro h
  have g := s.toPiece.gather_simplex f (y:=M.raw z) h
  have mem : M.raw z ∈ domain (onArc n a T.faces) := ⟨_,mem_image_of_mem _ f,h⟩
  refine ⟨s.child.put (gather n a m (M.raw z)),s.child.put_tile f (Finset.Subset.refl _) g,
    M.raw_injective ?_⟩
  rw [s.read_embed,s.child.raw_put ⟨I,f,g⟩]
  exact s.toPiece.spread_gather mem

end Part

end UltrametricPotentials.Moments.Flip
