import WSeam
/-! A contractible compact region cannot split into two connected closed
pieces whose common line has a gap. We lift integer transition functions
along a contraction by a uniform subdivision of time. -/
set_option autoImplicit false
noncomputable section
namespace UltrametricPotentials.Wolenski
open Set
open scoped Classical
abbrev I := Icc (0:ℝ) 1
def Contracts (R : Region) : Prop :=
  ∃ (H : ℝ × Plane → Plane) (p : Plane), ContinuousOn H (I ×ˢ R) ∧
    MapsTo H (I ×ˢ R) R ∧ (∀ x ∈ R, H (0,x) = p) ∧ ∀ x ∈ R, H (1,x) = x

variable {R A B : Region} {φ : Plane → ℝ}

theorem Contracts.left (k : Contracts (A ∪ B)) (a : IsCompact A) (b : IsCompact B)
    (n : (A ∩ B).Nonempty) (cv : Convex ℝ (A ∩ B)) : Contracts A := by
  obtain ⟨r,cr,mr,fix,_⟩ := retract a b n cv
  obtain ⟨H,p,c,m,i,j⟩ := k
  have sub : I ×ˢ A ⊆ I ×ˢ (A ∪ B) := fun _ h => ⟨h.1,.inl h.2⟩
  exact ⟨r ∘ H,r p,(cr.comp c m).mono sub,(mr.comp m).mono_left sub,
    fun x hx => congrArg r (i x (.inl hx)),
    fun x hx => (congrArg r (j x (.inl hx))).trans (fix x hx)⟩

private theorem closedOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {T : Set Y} {f : X → Y} (cs : IsClosed S) (ct : IsClosed T)
    (cf : ContinuousOn f S) : IsClosed (S ∩ f ⁻¹' T) := by
  obtain ⟨U,h,e⟩ := continuousOn_iff_isClosed.mp cf T ct
  rw [inter_comm,e]; exact h.inter cs

def bit (v : ℝ) : ℤ := if v < 0 then 0 else 1

private theorem bit_cont {f : Plane → ℝ} (cs : IsClosed R) (cf : ContinuousOn f R)
    (nz : ∀ x ∈ R, f x ≠ 0) : ContinuousOn (bit ∘ f) R := by
  have eq : R ∩ f ⁻¹' Iic 0 ∪ R ∩ f ⁻¹' Ici 0 = R := by
    ext x; simp only [mem_union,mem_inter_iff,mem_preimage,mem_Iic,mem_Ici]
    exact ⟨fun h => h.elim And.left And.left,fun h => (le_total (f x) 0).imp
      (fun u => ⟨h,u⟩) (fun u => ⟨h,u⟩)⟩
  apply eq ▸ (show ContinuousOn (bit ∘ f) (R ∩ f ⁻¹' Iic 0 ∪ R ∩ f ⁻¹' Ici 0) from ?_)
  refine ContinuousOn.union_isClosed (closedOn cs isClosed_Iic cf)
    (closedOn cs isClosed_Ici cf) ?_ ?_
  · exact (continuousOn_const (c := (0:ℤ))).congr fun x hx =>
      if_pos (lt_of_le_of_ne hx.2 (nz x hx.1))
  exact (continuousOn_const (c := (1:ℤ))).congr fun _ hx => if_neg (not_lt.mpr hx.2)

def Lift (A B : Region) (φ : Plane → ℝ) : Prop :=
  ∃ f g : Plane → ℤ, ContinuousOn f A ∧ ContinuousOn g B ∧
    ∀ x ∈ A ∩ B, f x - g x = bit (φ x)

private theorem move {C D : Region} {ψ : Plane → ℝ} (old : Lift A B φ)
    (a : IsClosed A) (b : IsClosed B) (c : IsClosed C) (d : IsClosed D)
    (eq : C ∪ D ⊆ A ∪ B) (cont : ContinuousOn φ (A ∪ B))
    (same : ∀ x ∈ (A ∩ D) ∪ (B ∩ C), 0 < φ x * ψ x) : Lift C D ψ := by
  obtain ⟨f,g,cf,cg,diff⟩ := old
  have label (x) (hx : x ∈ (A ∩ D) ∪ (B ∩ C)) : bit (φ x) = bit (ψ x) := by
    rcases mul_pos_iff.mp (same x hx) with ⟨p,q⟩|⟨p,q⟩
    · simp [bit,not_lt.mpr p.le,not_lt.mpr q.le]
    simp [bit,p,q]
  have ct (S : Region) (cs : IsClosed S) (sub : S ⊆ (A ∩ D) ∪ (B ∩ C)) :
      ContinuousOn (bit ∘ φ) S := by
    apply bit_cont cs (cont.mono (show S ⊆ A ∪ B from fun _ h =>
      (sub h).imp And.left And.left))
    exact fun x hx => left_ne_zero_of_mul (same x (sub hx)).ne'
  let F := fun x => if x ∈ A then f x else g x + bit (φ x)
  let G := fun x => if x ∈ B then g x else f x - bit (φ x)
  have fa (x) (m : x ∈ A) : F x = f x := if_pos m
  have gb (x) (m : x ∈ B) : G x = g x := if_pos m
  have fb (x) (m : x ∈ B) : F x = g x + bit (φ x) := by
    by_cases n : x ∈ A
    · rw [fa x n,← diff x ⟨n,m⟩]; ring
    exact if_neg n
  have ga (x) (m : x ∈ A) : G x = f x - bit (φ x) := by
    by_cases n : x ∈ B
    · rw [gb x n,← diff x ⟨m,n⟩]; ring
    exact if_neg n
  refine ⟨F,G,?_,?_,?_⟩
  · apply (ContinuousOn.union_isClosed (a.inter c) (b.inter c)
      (f := F) ((cf.mono inter_subset_left).congr fun x h => fa x h.1)
      (((cg.mono inter_subset_left).add (ct _ (b.inter c) subset_union_right)).congr
        fun x h => fb x h.1)).mono
    exact fun _ h => (eq (.inl h)).imp (fun m => ⟨m,h⟩) (fun m => ⟨m,h⟩)
  · apply (ContinuousOn.union_isClosed (a.inter d) (b.inter d)
      (f := G) (((cf.mono inter_subset_left).sub (ct _ (a.inter d) subset_union_left)).congr
        fun x h => ga x h.1) ((cg.mono inter_subset_left).congr fun x h => gb x h.1)).mono
    exact fun _ h => (eq (.inr h)).imp (fun m => ⟨m,h⟩) (fun m => ⟨m,h⟩)
  intro x hx
  rcases eq (.inl hx.1) with m|m
  · rw [fa x m,ga x m,sub_sub_cancel,label x (.inl ⟨m,hx.2⟩)]
  rw [fb x m,gb x m,add_sub_cancel_left,label x (.inr ⟨m,hx.1⟩)]

private theorem uniform_step {H : ℝ × Plane → Plane}
    (a : IsCompact A) (b : IsCompact B) (c : ContinuousOn H (I ×ˢ (A ∪ B)))
    (cp : Continuous φ) (nz : ∀ x ∈ A ∩ B, φ x ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ I, ∀ t ∈ I, |s-t| < δ → ∀ x ∈ A ∪ B,
      H (s,x) ∈ A → H (t,x) ∈ B → 0 < φ (H (s,x)) * φ (H (t,x)) := by
  let S := I ×ˢ (I ×ˢ (A ∪ B))
  let f := fun p : ℝ × ℝ × Plane => H (p.1,p.2.2)
  let g := fun p : ℝ × ℝ × Plane => H p.2
  have cf : ContinuousOn f S := c.comp' (continuous_fst.prodMk
    continuous_snd.snd).continuousOn fun _ h => ⟨h.1,h.2.2⟩
  have cg : ContinuousOn g S := c.comp' continuous_snd.continuousOn fun _ h => h.2
  have cs : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod (a.union b))
  let T := (S ∩ f ⁻¹' A) ∩ (S ∩ g ⁻¹' B) ∩
    (S ∩ (fun p => φ (f p) * φ (g p)) ⁻¹' Iic 0)
  have ct : IsCompact T := (cs.inter_right (((closedOn cs.isClosed a.isClosed cf).inter
    (closedOn cs.isClosed b.isClosed cg)).inter (closedOn cs.isClosed isClosed_Iic
      ((cp.comp_continuousOn cf).mul (cp.comp_continuousOn cg))))).of_isClosed_subset
        (by unfold T; exact ((closedOn cs.isClosed a.isClosed cf).inter
          (closedOn cs.isClosed b.isClosed cg)).inter (closedOn cs.isClosed isClosed_Iic
            ((cp.comp_continuousOn cf).mul (cp.comp_continuousOn cg))))
        (fun _ h => ⟨h.1.1.1,h⟩)
  let gap := fun p : ℝ × ℝ × Plane => |p.1-p.2.1|
  have pos (p) (hp : p ∈ T) : 0 < gap p := by
    apply abs_pos.mpr
    intro e
    have eq : f p = g p := by
      change p.1 - p.2.1 = 0 at e
      simp only [f,g,sub_eq_zero.mp e]
    have bad : φ (f p) * φ (g p) ≤ 0 := hp.2.2
    rw [eq,← sq] at bad
    exact not_le.mpr (sq_pos_of_ne_zero (nz _ ⟨eq ▸ hp.1.1.2,hp.1.2.2⟩)) bad
  obtain ⟨δ,d,lo⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ T, δ ≤ gap p := by
    by_cases m : T.Nonempty
    · obtain ⟨p,hp,h⟩ := ct.exists_isMinOn m (f := gap) (by unfold gap; fun_prop)
      exact ⟨_,pos p hp,fun _ hq => h hq⟩
    exact ⟨1,one_pos,fun p hp => (m ⟨p,hp⟩).elim⟩
  refine ⟨δ,d,?_⟩
  intro s hs t ht h x hx l r
  by_contra! bad
  have m : (s,t,x) ∈ S := ⟨hs,ht,hx⟩
  exact not_le.mpr h (lo (s,t,x) ⟨⟨⟨m,l⟩,m,r⟩,m,bad⟩)

theorem Contracts.lift (k : Contracts (A ∪ B)) (a : IsCompact A) (b : IsCompact B)
    (cp : Continuous φ) (nz : ∀ x ∈ A ∩ B, φ x ≠ 0) : Lift A B φ := by
  obtain ⟨H,p,c,m,i,j⟩ := k
  obtain ⟨δ,pos,step⟩ := uniform_step a b c cp nz
  let F := fun (t : ℝ) (x : Plane) => H (t,x)
  let X := fun t => (A ∪ B) ∩ F t ⁻¹' A
  let Y := fun t => (A ∪ B) ∩ F t ⁻¹' B
  have ct (t) (ht : t ∈ I) : ContinuousOn (F t) (A ∪ B) :=
    c.comp' (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨ht,h⟩)
  have eq (t) (ht : t ∈ I) : X t ∪ Y t = A ∪ B := by
    ext x
    exact ⟨fun h => h.elim And.left And.left,fun h =>
      (show F t x ∈ A ∪ B from m ⟨ht,h⟩).imp (fun r => ⟨h,r⟩) (fun r => ⟨h,r⟩)⟩
  have next (s t) (hs : s ∈ I) (ht : t ∈ I) (close : |s-t| < δ)
      (l : Lift (X s) (Y s) (φ ∘ F s)) : Lift (X t) (Y t) (φ ∘ F t) := by
    have cx (r) (hr : r ∈ I) : IsClosed (X r) :=
      closedOn (a.union b).isClosed a.isClosed (ct r hr)
    have cy (r) (hr : r ∈ I) : IsClosed (Y r) :=
      closedOn (a.union b).isClosed b.isClosed (ct r hr)
    apply move l (cx s hs) (cy s hs) (cx t ht) (cy t ht)
    · rw [eq s hs,eq t ht]
    · rw [eq s hs]; exact cp.comp_continuousOn (ct s hs)
    intro x hx
    rcases hx with h|h
    · exact step s hs t ht close x h.1.1 h.1.2 h.2.2
    rw [mul_comm]
    exact step t ht s hs (by rwa [abs_sub_comm]) x h.1.1 h.2.2 h.1.2
  obtain ⟨n,small⟩ := exists_nat_one_div_lt pos
  let u := fun k : ℕ => (k:ℝ) / (n+1 : ℝ)
  have dp : 0 < (n+1 : ℝ) := by positivity
  have mem (k) (hk : k ≤ n+1) : u k ∈ I :=
    ⟨div_nonneg (Nat.cast_nonneg _) dp.le,(div_le_one dp).mpr (by exact_mod_cast hk)⟩
  have all (k : ℕ) (hk : k ≤ n+1) : Lift (X (u k)) (Y (u k)) (φ ∘ F (u k)) := by
    induction k with
    | zero =>
      refine ⟨fun _ => bit (φ p),fun _ => 0,continuousOn_const,continuousOn_const,?_⟩
      intro x hx
      simp only [Function.comp_apply,F,u,Nat.cast_zero,zero_div,sub_zero,i x hx.1.1]
    | succ k ih =>
      apply next _ _ (mem k (by omega)) (mem _ hk) _ (ih (by omega))
      rw [abs_sub_comm,show u (k+1) - u k = 1/(n+1 : ℝ) by unfold u; push_cast; ring,
        abs_of_pos (by positivity)]
      exact small
  have l := all (n+1) le_rfl
  rw [show u (n+1) = 1 by simp only [u,Nat.cast_add,Nat.cast_one,div_self dp.ne']] at l
  obtain ⟨f,g,cf,cg,e⟩ := l
  have sub (x) (hx : x ∈ A ∪ B) : F 1 x = x := j x hx
  have sa : A ⊆ X 1 := fun x hx => ⟨.inl hx,show F 1 x ∈ A by rwa [sub x (.inl hx)]⟩
  have sb : B ⊆ Y 1 := fun x hx => ⟨.inr hx,show F 1 x ∈ B by rwa [sub x (.inr hx)]⟩
  refine ⟨f,g,cf.mono sa,cg.mono sb,?_⟩
  intro x hx
  rw [e x ⟨sa hx.1,sb hx.2⟩,Function.comp_apply,sub x (.inl hx.1)]

theorem no_gap (k : Contracts (A ∪ B)) (a : IsCompact A) (b : IsCompact B)
    (u : IsPreconnected A) (v : IsPreconnected B) (cp : Continuous φ)
    {p q : Plane} (hp : p ∈ A ∩ B) (hq : q ∈ A ∩ B)
    (l : φ p < 0) (r : 0 < φ q) : ∃ z ∈ A ∩ B, φ z = 0 := by
  by_contra! bad
  obtain ⟨f,g,cf,cg,e⟩ := k.lift a b cp bad
  have w := e p hp
  rw [u.constant cf hp.1 hq.1,v.constant cg hp.2 hq.2,e q hq] at w
  simp [bit,l,not_lt.mpr r.le] at w

end UltrametricPotentials.Wolenski
