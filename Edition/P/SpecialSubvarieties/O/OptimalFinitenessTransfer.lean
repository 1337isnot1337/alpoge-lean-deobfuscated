/- Reading edition
Proves that finitely many types cover every optimal subvariety, and that this property
transfers in both directions between two function families linked by a saturating period
representation.
-/

import P.SpecialSubvarieties.F.FiniteIndexClosedSetTransfer
set_option autoImplicit false
namespace Siegel4.FiniteIndexZilberPink
open Set Siegel2.F
variable {A G ι : Type} [Group G] {a : G → A → A} {Λ : Subgroup G} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)}

def FinitelyManyOptimal (X : Set A) (𝓕 : Set (A → ℂ)) (T : ι → Set A → Prop) (V : Set A) : Prop := ∃ 𝒰 : Set ι, 𝒰.Finite ∧
  ∀ W, Optimal2 X 𝓕 (fun S => ∃ i, T i S) V W → ∃ i ∈ 𝒰, ∃ S, T i S ∧ IsLeast {S | (∃ i, T i S) ∧ W ⊆ S} S

variable (c : PeriodRepresentation a Λ X 𝓕 𝓕') (n1 : hNPos4) (n : NoetherianClosedSystem X 𝓕) {T T' : ι → Set A → Prop}
  (t1 : ∀ i γ, ∃ i', ∀ S, T i S → T i' (a γ '' S)) (t2 : ∀ i S', T' i S' ↔ ∃ S, T i S ∧ S' = Siegel2.F.hom_isSaturated a ⊤ S)
  (mulVec_eq_zero_of_det_ne_zero : hasSpecialClosure X 𝓕 fun S => ∃ i, T i S)
include c n1 n t1 t2 mulVec_eq_zero_of_det_ne_zero
theorem PeriodRepresentation.logDetDefect {W : Set A} (w : Subvariety2 X 𝓕 W) :
    sectionMassDefect X 𝓕' (fun S => ∃ i, T' i S) (Siegel2.F.hom_isSaturated a ⊤ W) = sectionMassDefect X 𝓕 (fun S => ∃ i, T i S) W :=
  defect_saturate_eq c.cl n1 n c.act c.finite_top (fun S ⟨i, h⟩ γ _ => (t1 i γ).imp fun _ u => u S h) (fun S' =>
    ⟨fun ⟨i, h⟩ => ((t2 i S').1 h).imp fun _ u => ⟨⟨i, u.1⟩, u.2⟩, fun ⟨S, ⟨i, h⟩, e⟩ => ⟨i, (t2 i S').2 ⟨S, h, e⟩⟩⟩) mulVec_eq_zero_of_det_ne_zero w
theorem PeriodRepresentation.optimalCover_transfer_forward (h : ∀ V, Subvariety2 X 𝓕 V → FinitelyManyOptimal X 𝓕 T V) (V' : Set A) (v' : Subvariety2 X 𝓕' V') :
    FinitelyManyOptimal X 𝓕' T' V' := by
  obtain ⟨V, v, rfl⟩ := exists_preimage_optimal c.cl n1 n c.act c.finite_top v'
  refine (h V v).imp fun 𝒰 u => ⟨u.1, fun W' ⟨hClosed24, hSub20, hProper4⟩ => ?_⟩
  obtain ⟨W, w, l, rfl⟩ := exists_subvariety_of_saturate c.cl n1 n c.act c.finite_top hClosed24 v.1 hSub20
  obtain ⟨i, hi, S, b, ⟨-, b1⟩, b2⟩ := u.2 W ⟨w, l, fun Z z y x => by
    rw [← c.logDetDefect n1 n t1 t2 mulVec_eq_zero_of_det_ne_zero w, ← c.logDetDefect n1 n t1 t2 mulVec_eq_zero_of_det_ne_zero z]
    exact hProper4 _ (c.sub2 z) (saturate_ssubset_saturate n1 n c.act c.finite_top w z y) (saturate_mono x)⟩
  have hMem2 := (t2 i _).2 ⟨S, b, rfl⟩
  refine ⟨i, hi, _, hMem2, ⟨⟨i, hMem2⟩, saturate_mono b1⟩, fun S' ⟨⟨j, p⟩, q⟩ => ?_⟩
  obtain ⟨R, r, rfl⟩ := (t2 j S').1 p
  have r' := (mulVec_eq_zero_of_det_ne_zero.1 R ⟨j, r⟩).1
  obtain ⟨γ, t, e⟩ := exists_translate_containing n1 n c.finite_top w r' ((subset_saturate c.act (subset_of_closed3 w.1)).trans q)
  exact (saturate_mono (b2 ⟨(t1 j γ).imp fun _ u => u R r, e⟩)).trans (saturate_image c.act t (subset_of_closed3 r')).subset
theorem PeriodRepresentation.optimalCover_transfer_backward (h : ∀ V, Subvariety2 X 𝓕' V → FinitelyManyOptimal X 𝓕' T' V) (V₀ : Set A) (v₀ : Subvariety2 X 𝓕 V₀) :
    FinitelyManyOptimal X 𝓕 T V₀ := by
  by_contra hVZero3
  obtain ⟨V, ⟨v, hV⟩, m⟩ := n.wf {V | Subvariety2 X 𝓕 V ∧ ¬ FinitelyManyOptimal X 𝓕 T V} ⟨V₀, v₀, hVZero3⟩ fun _ u => u.1.1
  obtain ⟨i, cp, un, -⟩ := n1 A X 𝓕 n
  have hClosed := fun {W} (w : Subvariety2 X 𝓕 W) => subset_saturate c.act (subset_of_closed3 w.1)
  have logDetDefect := fun {W} (w : Subvariety2 X 𝓕 W) => c.logDetDefect n1 n t1 t2 mulVec_eq_zero_of_det_ne_zero w
  have := c.fin
  obtain ⟨𝒰, u1, hCover⟩ := h _ (c.sub2 v)
  choose τ hτ using t1
  have f := ((c.finite_top V v.1).1.inter_of_left {Y | ¬ V ⊆ Y}).biUnion
    (t := fun Y => {Z | Maximal (fun Z => Subvariety2 X 𝓕 Z ∧ Z ⊆ V ∩ Y) Z})
    fun Y ⟨⟨γ, _, e⟩, _⟩ => (cp _ (i V Y v.1 (e ▸ c.mv V v.1 γ))).1
  choose! 𝒱 f1 f2 using fun V₁ (u : V₁ ∈ f.toFinset) => (mem_iUnion₂.1 (f.mem_toFinset.1 u)).elim fun Y y =>
    y.elim fun y b => (by_contra fun z => y.2 ((m ⟨b.1.1, z⟩ (b.1.2.trans inter_subset_left)).trans
      (b.1.2.trans inter_subset_right)) : FinitelyManyOptimal X 𝓕 T V₁)
  refine hV ⟨_, (u1.image2 (fun i (q : G ⧸ Λ) => τ i q.out) finite_univ).union (f.toFinset.finite_toSet.biUnion f1),
    fun W ⟨hClosed24, hSub20, hProper4⟩ => ?_⟩
  by_cases hW : ∃ γ, W ⊆ a γ '' V ∧ ¬ V ⊆ a γ '' V
  · obtain ⟨γ, b1, b2⟩ := hW
    obtain ⟨hMem, hSubset⟩ := cp _ (i V _ v.1 (c.mv V v.1 γ))
    obtain ⟨V₁, hV1, hSub⟩ := (un _ hMem fun _ u => u.1.1.1).2 W hClosed24 ((subset_inter hSub20 b1).trans hSubset.subset)
    have hMemFinset := f.mem_toFinset.2 (mem_biUnion ⟨⟨γ, trivial, rfl⟩, b2⟩ hV1)
    exact (f2 V₁ hMemFinset W ⟨hClosed24, hSub, fun W' x y z => hProper4 W' x y (z.trans (hV1.1.2.trans inter_subset_left))⟩).imp
      fun _ u => ⟨.inr (mem_biUnion hMemFinset u.1), u.2⟩
  obtain ⟨j, hj, _, p, ⟨-, p1⟩, p2⟩ := hCover _ ⟨c.sub2 hClosed24, saturate_mono hSub20, fun W' x y z => by
    obtain ⟨Y, hYMem, y2, rfl⟩ := exists_subvariety_of_saturate c.cl n1 n c.act c.finite_top x v.1 z
    obtain ⟨γ, t, b⟩ := exists_translate_containing n1 n c.finite_top hClosed24 hYMem.1 ((hClosed hClosed24).trans y.1)
    have hSpecialVal := subvariety_image c.act c.finite_top t hYMem
    have e := saturate_image c.act t (subset_of_closed3 hYMem.1)
    have b1 : a γ '' V ⊆ V := c.strict n.wf v.1 (subvariety_image c.act c.finite_top t v)
      (by_contra fun z => hW ⟨γ, b.trans (image_mono y2), z⟩) fun _ ⟨x, u, e⟩ => ⟨γ, t, x, u, e.symm⟩
    rw [← e, logDetDefect hClosed24, logDetDefect hSpecialVal]
    exact hProper4 _ hSpecialVal ⟨b, fun l => y.2 (e.superset.trans (saturate_mono l))⟩ ((image_mono y2).trans b1)⟩
  obtain ⟨R, r, rfl⟩ := (t2 j _).1 p
  have r' := mulVec_eq_zero_of_det_ne_zero.1 R ⟨j, r⟩
  obtain ⟨γ, t, e⟩ := exists_translate_containing n1 n c.finite_top hClosed24 r'.1 ((hClosed hClosed24).trans p1)
  obtain ⟨S, ⟨⟨k, s⟩, b1⟩, b2⟩ := mulVec_eq_zero_of_det_ne_zero.2 W hClosed24
  have l := b2 ⟨⟨_, hτ j γ R r⟩, e⟩
  refine ⟨_, .inl ⟨j, hj, γ, trivial, rfl⟩, S, ?_, ⟨⟨k, s⟩, b1⟩, b2⟩
  rw [l.antisymm (c.strict n.wf (mulVec_eq_zero_of_det_ne_zero.1 S ⟨k, s⟩).1 (subvariety_image c.act c.finite_top t r') l fun _ ⟨x, u, e⟩ =>
    p2 ⟨⟨k, (t2 k _).2 ⟨S, s, rfl⟩⟩, saturate_mono b1⟩ ⟨γ, t, x, u, e.symm⟩), ← c.outputMatrix r'.1]
  exact hτ j _ R r

end Siegel4.FiniteIndexZilberPink
