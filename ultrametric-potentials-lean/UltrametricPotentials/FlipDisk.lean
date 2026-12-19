import FlipRealized
/-! The full potential on a recursively triangulated disk and the effect
of the local flip. The four attached arms need not be single sides. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Moments.Flip
open Intrinsic Perturb Vary Reduce
open scoped Classical
variable {α : Type} {Y : Type*} [MetricSpace Y] {p : α → Plane} {a b c d : α}
  {i j : Plane} {k s t u : ℝ} {Q : Rule α Y} {L R B C : Arm α} {w : Plane → ℝ}


def armCost (w : Plane → ℝ) (p : α → Plane) : Arm α → α → α → ℝ
  | .side,_,_ => 0
  | .fork L c R,a,b => weight w (p a) (p c) (p b) + armCost w p L a c + armCost w p R c b

def phi (w : Plane → ℝ) (p : α → Plane) (S : Disk α) :=
  armCost w p S.left S.a S.b + armCost w p S.right S.b S.a

theorem phi_turn (w : Plane → ℝ) (p : α → Plane) (a b c : α) (L B C : Arm α) :
    phi w p (focus b c a B C L) = phi w p (focus a b c L B C) := by
  simp only [phi,focus,armCost,rotate_weight w (p b) (p c) (p a)]
  ring

theorem phi_swap (w : Plane → ℝ) (p : α → Plane) (S : Disk α) :
    phi w p S.swap = phi w p S := add_comm _ _

theorem phi_patch (w : Plane → ℝ) (p : α → Plane) (a b c d : α) (L R B C : Arm α) :
    phi w p (focus a b c (.fork L d R) B C) = pairCost w (p a) (p b) (p c) (p d) +
      armCost w p L a d + armCost w p R d b + armCost w p B b c + armCost w p C c a := by
  simp only [phi,focus,armCost,pairCost,rotate_weight w (p a) (p b) (p c)]
  ring

theorem phi_difference (h : ConvexQuad (p a) (p b) (p c) (p d)) (w : Plane → ℝ)
    (L R B C : Arm α) :
    phi w p (focus a b c (.fork L d R) B C) -
      phi w p (focus d c a (.fork R b B) C L) = defect w (p a) (p b) (p c) (p d) / 2 := by
  rw [phi_patch,phi_patch,← cost_identity h w]
  ring

theorem positive_focus :
    Positive p (focus a b c L B C) ↔ 0 < area (p a) (p b) (p c) ∧
      All (fun x y z => 0 < area (p x) (p y) (p z)) L a b ∧
      All (fun x y z => 0 < area (p x) (p y) (p z)) B b c ∧
      All (fun x y z => 0 < area (p x) (p y) (p z)) C c a := by
  simp only [Positive,Every,focus,All,rotate (p a) (p b) (p c),and_left_comm]

theorem pair_positive (pos : Positive p (focus a b c (.fork L d R) B C)) :
    PairPos (p a) (p b) (p c) (p d) := by
  rw [positive_focus,All] at pos
  exact ⟨pos.1,pos.2.1.1⟩

theorem flip_positive (h : ConvexQuad (p a) (p b) (p c) (p d))
    (pos : Positive p (focus a b c (.fork L d R) B C)) :
    Positive p (focus d c a (.fork R b B) C L) := by
  rw [positive_focus,All] at pos ⊢
  obtain ⟨_,⟨_,l,r⟩,u,v⟩ := pos
  exact ⟨h.dca,⟨h.dbc,r,u⟩,v,l⟩

theorem flip_rim (a b c d : α) (L R B C : Arm α) :
    List.IsRotated (focus a b c (.fork L d R) B C).rim (focus d c a (.fork R b B) C L).rim := by
  simpa only [focus,Disk.rim,Arm.inside,List.append_assoc,List.cons_append] using
    (List.isRotated_append (l:=a :: L.inside)
      (l':=(d :: R.inside) ++ (b :: B.inside) ++ (c :: C.inside)))

/-- Short maps on the patch are characterized by their restrictions.
The four exterior trace tests may be arbitrary. -/
theorem solve_patch (h : ConvexQuad (p a) (p b) (p c) (p d)) :
    Solves p k Q (focus a b c (.fork L d R) B C) ↔
    ∃ f, Short k (patch (p a) (p b) (p c) (p d)) f ∧ Fits p k Q L a d f ∧
      Fits p k Q R d b f ∧ Fits p k Q B b c f ∧ Fits p k Q C c a f := by
  rw [focus_iff]
  simp only [Fits]
  constructor
  · rintro ⟨f,l,⟨g,r,e,u,v⟩,z,w⟩
    have cross : ∀ x ∈ tri (p a) (p b) (p c), ∀ y ∈ tri (p a) (p d) (p b),
        ∃ q ∈ tri (p a) (p b) (p c) ∩ tri (p a) (p d) (p b), q ∈ seg x y ∧ f q = g q := by
      intro x hx y hy
      obtain ⟨q,m,s⟩ := h.cross hx hy
      exact ⟨q,by rw [h.toPairPos.shared]; exact m,s,e m⟩
    obtain ⟨q,gq,m,n⟩ := l.paste r cross (Set.Subset.refl _)
    exact ⟨q,gq,u.change (n.mono (edge₁ _ _ _)),v.change (n.mono (edge₂ _ _ _)),
      z.change (m.mono (edge₂ _ _ _)),w.change (m.mono (edge₃ _ _ _))⟩
  rintro ⟨f,g,l,r,z,w⟩
  exact ⟨f,g.sub Set.subset_union_left,⟨f,g.sub Set.subset_union_right,Set.eqOn_refl _ _,l,r⟩,z,w⟩

theorem flip_traces (h : ConvexQuad (p a) (p b) (p c) (p d)) :
    Solves p k Q (focus a b c (.fork L d R) B C) ↔
    Solves p k Q (focus d c a (.fork R b B) C L) := by
  rw [solve_patch h,solve_patch h.other,h.same_patch]
  constructor
  · rintro ⟨f,g,l,r,u,v⟩
    exact ⟨f,g,r,u,v,l⟩
  rintro ⟨f,g,r,u,v,l⟩
  exact ⟨f,g,l,r,u,v⟩

end UltrametricPotentials.Moments.Flip
