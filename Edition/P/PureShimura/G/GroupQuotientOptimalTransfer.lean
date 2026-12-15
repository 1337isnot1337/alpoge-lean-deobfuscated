/- Reading edition
Proves a union cardinality bound and relates optimal subvarieties before and after
saturation under a group action via translate intersections, establishing period transfer
of optimal counts.
-/

import P.PureShimura.Z.ZilberPinkReductionStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteCoords.GradedForms
open Set Siegel2.F Siegel4.FiniteIndexZilberPink

theorem encard_le_card_mul_of_cover {α I : Type} [Fintype I] {S : I → Set α} {c : ℕ} (h : ∀ i, (S i).encard ≤ c) {T : Set α} (k : ∀ x ∈ T, ∃ i, x ∈ S i) :
    T.encard ≤ (Fintype.card I * c : ℕ) := by
  classical
  have : ∀ s : Finset I, (⋃ i ∈ s, S i).encard ≤ (s.card * c : ℕ) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s n ih =>
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem n, add_one_mul, add_comm, Nat.cast_add]
      exact (encard_union_le _ _).trans (add_le_add (h i) ih)
  exact (encard_le_encard fun x u => let ⟨i, v⟩ := k x u; mem_biUnion (Finset.mem_univ i) v).trans (this .univ)

variable {A G : Type} [Group G] {a : G → A → A} {Λ : Subgroup G} {X V W Y : Set A} {𝓕 𝓕' : Set (A → ℂ)} {SpecialSet2 isSpecial : Set A → Prop}
variable (a V) in
def cosetTranslate (q : G ⧸ Λ) : Set A := a q.out '' V
variable (a V) in
def translateIntersection (s : Set (G ⧸ Λ)) : Set A := V ∩ ⋂ q ∈ s, cosetTranslate a V q
variable (c : PeriodRepresentation a Λ X 𝓕 𝓕')
include c
theorem eq_of_comp_equiv_symm_eq (v : Siegel2.F.Closed2 X 𝓕 V) {γ} (w : W ⊆ V) (b : W ⊆ a γ '' Y) (y : Y ⊆ translateIntersection a V {q : G ⧸ Λ | W ⊆ cosetTranslate a V q}) : a γ '' Y ⊆ V := by
  have := c.fin
  have hTranslate : ∀ q : G ⧸ Λ, W ⊆ cosetTranslate a V q → a γ '' Y ⊆ cosetTranslate a V (γ • q) := fun q u => by
    rw [← MulAction.Quotient.mk_smul_out, cosetTranslate, c.outputMatrix v, smul_eq_mul, c.mul _ _ (subset_of_closed3 v)]
    exact image_mono fun x m => mem_iInter₂.1 (y m).2 q u
  have o : cosetTranslate a V ((1 : G) : G ⧸ Λ) = V := (c.outputMatrix v 1).trans ((image_congr fun x u => (c.act x (subset_of_closed3 v u)).1).trans (image_id' V))
  have m : MapsTo (γ • ·) {q : G ⧸ Λ | W ⊆ cosetTranslate a V q} {q : G ⧸ Λ | W ⊆ cosetTranslate a V q} := fun q u => b.trans (hTranslate q u)
  obtain ⟨q, u, f⟩ := (((toFinite _).injOn_iff_bijOn_of_mapsTo m).1 (MulAction.injective γ).injOn).surjOn (w.trans o.superset)
  exact (hTranslate q u).trans ((congrArg (cosetTranslate a V) f).trans o).subset
variable (n1 : hNPos4) (n : NoetherianClosedSystem X 𝓕) (hMassEq : ∀ {W}, Siegel2.F.Subvariety2 X 𝓕 W → Siegel2.F.sectionMassDefect X 𝓕' isSpecial (hom_isSaturated a ⊤ W) = Siegel2.F.sectionMassDefect X 𝓕 SpecialSet2 W)
include n1 n
theorem exists_translate_eq_of_saturation (w : Siegel2.F.Subvariety2 X 𝓕 W) (y : Siegel2.F.Subvariety2 X 𝓕 Y) (e : hom_isSaturated a ⊤ Y = hom_isSaturated a ⊤ W) : ∃ q : G ⧸ Λ, cosetTranslate a Y q = W := by
  obtain ⟨δ, t, l⟩ := exists_translate_containing n1 n c.finite_top w y.1 ((subset_saturate c.act (subset_of_closed3 w.1)).trans e.superset)
  refine ⟨δ, (c.outputMatrix y.1 δ).trans ((c.strict n.wf w.1 (subvariety_image c.act c.finite_top t y) l ?_).antisymm l)⟩
  rintro _ ⟨x, u, rfl⟩
  exact e.subset ⟨δ, t, x, u, rfl⟩
include hMassEq
theorem down2 (v : Siegel2.F.Closed2 X 𝓕' V) (w : Siegel2.F.Optimal2 X 𝓕' isSpecial V W) : ∃ Y, Siegel2.F.Optimal2 X 𝓕 SpecialSet2 V Y ∧ hom_isSaturated a ⊤ Y = W := by
  obtain ⟨Y, y, rfl⟩ := exists_preimage_optimal c.cl n1 n c.act c.finite_top w.1
  refine ⟨Y, ⟨y, (subset_saturate c.act (subset_of_closed3 y.1)).trans w.2.1, fun Z z l u => ?_⟩, rfl⟩
  rw [← hMassEq y, ← hMassEq z]
  exact w.2.2 _ (c.sub2 z) (saturate_ssubset_saturate n1 n c.act c.finite_top y z l) ((saturate_mono u).trans ((c.cl V).1 v).2.subset)
theorem up (v : Siegel2.F.Closed2 X 𝓕 V) (v' : Siegel2.F.Closed2 X 𝓕 (translateIntersection a V {q : G ⧸ Λ | W ⊆ cosetTranslate a V q})) (w : Siegel2.F.Optimal2 X 𝓕 SpecialSet2 V W) :
    Siegel2.F.Optimal2 X 𝓕' isSpecial (hom_isSaturated a ⊤ (translateIntersection a V {q : G ⧸ Λ | W ⊆ cosetTranslate a V q})) (hom_isSaturated a ⊤ W) := by
  refine ⟨c.sub2 w.1, saturate_mono (subset_inter w.2.1 (subset_iInter₂ fun _ u => u)), fun W' x y z => ?_⟩
  obtain ⟨Y, hYSpec, y2, rfl⟩ := exists_subvariety_of_saturate c.cl n1 n c.act c.finite_top x v' z
  obtain ⟨γ, t, b⟩ := exists_translate_containing n1 n c.finite_top w.1 hYSpec.1 ((subset_saturate c.act (subset_of_closed3 w.1.1)).trans y.1)
  have hSpecialVal := subvariety_image c.act c.finite_top t hYSpec
  have e := saturate_image c.act t (subset_of_closed3 hYSpec.1)
  rw [← e, hMassEq w.1, hMassEq hSpecialVal]
  exact w.2.2 _ hSpecialVal ⟨b, fun l => y.2 (e.superset.trans (saturate_mono l))⟩ (eq_of_comp_equiv_symm_eq c v w.2.1 b y2)

omit c n1 n hMassEq in
theorem cast_val_of_dvd : PeriodBoundsReduction := fun n1 A G _ a Λ X 𝓕 𝓕' SpecialSet2 isSpecial c n s1 s2 hS => by
  have hMassEq := fun {W} (w : Siegel2.F.Subvariety2 X 𝓕 W) => defect_saturate_eq c.cl n1 n c.act c.finite_top (fun S u γ _ => s1 S u γ) s2 hS w
  refine ⟨fun V v => le_trans (encard_le_encard fun W => down2 c n1 n hMassEq v) (encard_image_le (hom_isSaturated a ⊤) _), fun b => ?_⟩
  have := c.fin
  have := Fintype.ofFinite (Set (G ⧸ Λ) × (G ⧸ Λ))
  choose! rep r1 r2 using fun W (w : Siegel2.F.Subvariety2 X 𝓕' W) => exists_preimage_optimal c.cl n1 n c.act c.finite_top w
  refine ⟨Fintype.card (Set (G ⧸ Λ) × (G ⧸ Λ)) * b, fun 𝒦 k V v => ?_⟩
  have m : ∀ s : Set (G ⧸ Λ), translateIntersection a V s ∈ 𝒦 := fun s => by
    induction s, s.toFinite using Set.Finite.induction_on with
    | empty => rwa [translateIntersection, biInter_empty, inter_univ]
    | insert _ _ ih => rw [translateIntersection, biInter_insert, inter_left_comm]; exact (k _ ((k V v).2.1 _)).2.2.1 _ ih
  refine encard_le_card_mul_of_cover (S := fun i : Set (G ⧸ Λ) × (G ⧸ Λ) => (fun W => cosetTranslate a (rep W) i.2) '' {W | Siegel2.F.Optimal2 X 𝓕' isSpecial (hom_isSaturated a ⊤ (translateIntersection a V i.1)) W})
    (fun i => (encard_image_le _ _).trans (k _ (m i.1)).2.2.2) fun W w => ?_
  obtain ⟨q, e⟩ := exists_translate_eq_of_saturation c n1 n w.1 (r1 _ (c.sub2 w.1)) (r2 _ (c.sub2 w.1))
  exact ⟨(_, q), _, up c n1 n hMassEq (k V v).1 (k _ (m _)).1 w, e⟩

end PureShimura2.FiniteCoords.GradedForms
