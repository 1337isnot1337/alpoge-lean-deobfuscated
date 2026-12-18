/- Reading edition
Proves that a sequence of blowups makes a nonzero ideal sheaf locally principal on a smooth integral quasi-compact scheme in
characteristic zero. The proof tracks products, pullbacks and supports, and obtains simple normal crossings for the radical.
-/

import R.AdditionalResults.R.ResolutionOfSingularitiesCharZero
import P.Hyperbolicity.L.LogPluriformsAndArithmeticFiniteness

noncomputable section

open CategoryTheory AlgebraicGeometry SchemeGeometry

namespace ArithmeticCore.Hyperbolic2.Log2

theorem resolution_exists : SchemeGeometryWitnessExistence := by
  obtain ⟨R, hR, -, -⟩ := global_resolution_exists.{0}
  exact ⟨R, hR⟩

namespace Principalization

def LocallyPrincipal {X : Scheme.{0}} (Q : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ V : X.affineOpens, x ∈ V.1 ∧ ∃ g : Γ(X, V.1), Q.ideal V = Ideal.span {g}

theorem exists_affine_open_subset {X : Scheme.{0}} {x : X} {O : X.Opens} (hx : x ∈ O) :
    ∃ W : X.affineOpens, x ∈ W.1 ∧ W.1 ≤ O := by
  obtain ⟨U, hU, hxU, hUSub⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens X) hx
  exact ⟨⟨U, hU⟩, hxU, hUSub⟩

theorem principal_on_smaller_affine {X : Scheme.{0}} (Q : X.IdealSheafData) {V W : X.affineOpens}
    (h : W.1 ≤ V.1) {g : Γ(X, V.1)} (hg : Q.ideal V = Ideal.span {g}) :
    ∃ g' : Γ(X, W.1), Q.ideal W = Ideal.span {g'} := by
  have e := Scheme.IdealSheafData.comap_ideal_eq_map Q (𝟙 X) V W h
  rw [Scheme.IdealSheafData.comap_id, hg, Ideal.map_span, Set.image_singleton] at e
  exact ⟨_, e⟩

theorem locally_principal_top (X : Scheme.{0}) : LocallyPrincipal (⊤ : X.IdealSheafData) := by
  intro x
  obtain ⟨V, hV⟩ := Scheme.exists_affineOpen_mem x
  exact ⟨V, hV, 1, by rw [Ideal.span_singleton_one, Scheme.IdealSheafData.ideal_top]; rfl⟩

theorem locally_principal_of_cartier {X : Scheme.{0}} {Q : X.IdealSheafData}
    (h : isEffectiveCartierIdeal Q) : LocallyPrincipal Q := by
  intro x
  obtain ⟨U, f, hx, -, hf⟩ := h x
  exact ⟨U, hx, f, hf⟩

theorem LocallyPrincipal.mul {X : Scheme.{0}} {Q R : X.IdealSheafData} (hQ : LocallyPrincipal Q)
    (hR : LocallyPrincipal R) : LocallyPrincipal (Q * R) := by
  intro x
  obtain ⟨V₁, hx₁, g₁, h₁⟩ := hQ x
  obtain ⟨V₂, hx₂, g₂, h₂⟩ := hR x
  obtain ⟨W, hxW, hW⟩ := exists_affine_open_subset (show x ∈ V₁.1 ⊓ V₂.1 from ⟨hx₁, hx₂⟩)
  obtain ⟨a, ha⟩ := principal_on_smaller_affine Q (hW.trans inf_le_left) h₁
  obtain ⟨b, hb⟩ := principal_on_smaller_affine R (hW.trans inf_le_right) h₂
  refine ⟨W, hxW, a * b, ?_⟩
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, ha, hb,
    Ideal.span_singleton_mul_span_singleton]

theorem LocallyPrincipal.comap2 {X Y : Scheme.{0}} {Q : Y.IdealSheafData} (hQ : LocallyPrincipal Q)
    (f : X ⟶ Y) : LocallyPrincipal (Q.comap f) := by
  intro x
  obtain ⟨V, hxV, g, hg⟩ := hQ (f x)
  obtain ⟨W, hxW, hW⟩ := exists_affine_open_subset (show x ∈ f ⁻¹ᵁ V.1 from hxV)
  have e := Scheme.IdealSheafData.comap_ideal_eq_map Q f V W hW
  rw [hg, Ideal.map_span, Set.image_singleton] at e
  exact ⟨W, hxW, _, e⟩

theorem cartier_of_locally_principal {X : Scheme.{0}} [IsReduced X] {Q : X.IdealSheafData}
    (hQ : LocallyPrincipal Q) (hnz : SupportContainsNoComponent Q) : isEffectiveCartierIdeal Q := by
  intro x
  obtain ⟨V, hxV, g, hg⟩ := hQ x
  refine ⟨V, g, hxV, ?_, hg⟩
  have key : ∀ h : Γ(X, V.1), h * g = 0 → h = 0 := by
    intro h hh
    rw [← AlgebraicGeometry.basicOpen_eq_bot_iff]
    by_contra hNonzero
    obtain ⟨y, hy⟩ : ∃ y, y ∈ X.basicOpen h := by
      by_contra hc
      apply hNonzero
      ext z
      exact ⟨fun hz => (hc ⟨z, hz⟩).elim, fun hz => hz.elim⟩
    have hsub : ((X.basicOpen h : X.Opens) : Set X) ⊆ (Q.support : Set X) := by
      intro z hz
      have hzV : z ∈ V.1 := X.basicOpen_le h hz
      rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem hzV, hg,
        Scheme.mem_zeroLocus_iff]
      intro f hf hzf
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hf
      rw [Scheme.basicOpen_mul] at hzf
      have h1 : z ∈ X.basicOpen (h * g) := by
        rw [Scheme.basicOpen_mul]
        exact ⟨hz, hzf.2⟩
      rw [hh, Scheme.basicOpen_zero] at h1
      exact h1
    have hC := irreducibleComponent_mem_irreducibleComponents y
    apply hnz _ hC
    intro c hc
    by_contra hLe
    obtain ⟨z, -, hZInFirst, hZInBasic⟩ := hC.1.isPreirreducible _ _ (X.basicOpen h).isOpen
      (Q.support.isClosed.isOpen_compl) ⟨y, mem_irreducibleComponent, hy⟩ ⟨c, hc, hLe⟩
    exact hZInBasic (hsub hZInFirst)
  rw [mem_nonZeroDivisors_iff]
  exact ⟨fun h hh => key h (by rw [mul_comm]; exact hh), key⟩

theorem preimage_support_subset_union {X X₁ : Scheme.{0}} [IsNoetherian X₁] (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    π ⁻¹' (D.support : Set X) ⊆
      ((strictTransformIdeal π Z D).support : Set X₁) ∪ ((Z.comap π).support : Set X₁) := by
  intro y hy
  by_cases hYSupport2 : y ∈ (Z.comap π).support
  · exact Or.inr hYSupport2
  · left
    have hyU : y ∈ exceptionalComplement π Z := by
      rw [← SetLike.mem_coe, coe_exceptional_complement]
      exact hYSupport2
    have h1 : (⟨y, hyU⟩ : (exceptionalComplement π Z).toScheme) ∈
        ((D.comap π).comap (exceptionalComplement π Z).ι).support := by
      exact Scheme.IdealSheafData.mem_support_comap_iff.mpr
        (Scheme.IdealSheafData.mem_support_comap_iff.mpr hy)
    rw [← strict_transform_on_complement π Z D] at h1
    exact Scheme.IdealSheafData.mem_support_comap_iff.mp h1

theorem support_list_prod {X : Scheme.{0}} (L : List X.IdealSheafData) :
    (L.prod.support : Set X) = ⋃ D ∈ L, (D.support : Set X) := by
  induction L with
  | nil =>
      simp [Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.support_top]
  | cons D L ih =>
      rw [List.prod_cons, Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup, ih]
      simp

theorem radical_condition_of_iso_comap {W Y : Scheme.{0}} (φ : Y ⟶ W) [IsIso φ] (D : W.IdealSheafData)
    (h : hasSimpleNormalCrossings (D.comap φ).radical) : hasSimpleNormalCrossings D.radical := by
  have e : D.radical.comap φ = (D.comap φ).radical := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support (I := D),
      vanishing_ideal_comap_open_immersion,
      ← Scheme.IdealSheafData.vanishingIdeal_support (I := D.comap φ)]
    congr 1
    apply SetLike.ext'
    ext z
    rw [coe_closed_preimage]
    exact Scheme.IdealSheafData.mem_support_comap_iff.symm
  refine hasSimpleNormalCrossings.of_open_cover2 _ (fun _ : PUnit.{1} => Y) (fun _ => φ)
    (fun _ => inferInstance) ?_ (fun _ => by rw [e]; exact h)
  intro x
  refine ⟨PUnit.unit, (inv φ) x, ?_⟩
  rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
  rfl

theorem radical_condition_of_divisor_list {k : Type} [Field k] {W : Scheme.{0}} (p : W ⟶ Spec (CommRingCat.of k))
    [Smooth p] (E : List W.IdealSheafData) (hE : IsSimpleNormalCrossings p E) : hasSimpleNormalCrossings E.prod.radical := by
  have hBotProp : CenterHasNormalCrossings p (⊥ : W.IdealSheafData) E := by
    intro x _
    obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hE.2 x
    refine ⟨U, hxU, m, c, a, ∅, h1, h2, h3, ?_⟩
    rw [restrict_ideal_eq_comap, EtaleCoordinateChart.coordinate_ideal_eq_comap, coordinate_subspace_ideal_empty]
    simp
  haveI : IsIso (⊤ : (⊥ : W.IdealSheafData).subscheme.Opens).ι := by
    rw [← Scheme.topIso_hom]
    infer_instance
  have hcomp : ∀ D ∈ E, ∀ C ∈ irreducibleComponents
      ↥(⊤ : (⊥ : W.IdealSheafData).subscheme.Opens).toScheme,
      ¬ (((⊤ : (⊥ : W.IdealSheafData).subscheme.Opens).ι ≫
        (⊥ : W.IdealSheafData).subschemeι).base '' C ⊆ (D.support : Set W)) := by
    intro D hD C hC hEffective
    have hc : isEffectiveCartierIdeal (D.comap (asIso ((⊤ : (⊥ : W.IdealSheafData).subscheme.Opens).ι ≫
        (⊥ : W.IdealSheafData).subschemeι)).hom) :=
      (hE.1 D hD).1.comap_iso _
    apply hc.component_not_subset_support hC
    intro c hcMem
    exact Scheme.IdealSheafData.mem_support_comap_iff.mpr (hEffective ⟨c, hcMem, rfl⟩)
  have h := restricted_boundary_radical_property k W p E ⊥ hE hBotProp ⊤
    (by rw [TopologicalSpace.Opens.coe_top]; exact isClosed_univ) hcomp
  exact radical_condition_of_iso_comap _ _ h

end Principalization

open Principalization in
theorem principalization : ExistsRegularLift := by
  intro k _ _ X f _ _ _ J hJProp
  haveI : IsNoetherian X := noetherian_of_finite_type f
  have hSupportNe : (J.support : Set X) ≠ Set.univ := by
    intro h
    apply hJProp
    rw [← Scheme.IdealSheafData.support_eq_top_iff]
    exact SetLike.ext' (by rw [h, TopologicalSpace.Closeds.coe_top])
  have hnz : SupportContainsNoComponent J := no_component_of_support_ne_univ J hSupportNe
  have hE : IsSimpleNormalCrossings f ([] : List X.IdealSheafData) := simple_normal_crossings_nil_of_smooth f
  let s := chosenPrincipalization.{0} k X f J hnz [] hE
  have htop : s.ideal s.length = ⊤ :=
    chosen_principalization_requirements.mainStep2 k X f J hnz [] hE
  let U₀ : X.Opens := J.support.compl
  have inv : ∀ i, i ≤ s.length → ∃ Q : (s.obj2 i).IdealSheafData,
      J.comap (s.structureMap2 i) = Q * s.ideal i ∧ LocallyPrincipal Q ∧
      SupportContainsNoComponent (J.comap (s.structureMap2 i)) ∧
      (Q.support : Set (s.obj2 i)) ⊆ ⋃ D ∈ s.boundary i, (D.support : Set (s.obj2 i)) ∧
      (⋃ D ∈ s.boundary i, (D.support : Set (s.obj2 i))) ⊆
        (s.structureMap2 i) ⁻¹' (J.support : Set X) ∧
      ∃ g : U₀.toScheme ⟶ s.obj2 i, g ≫ s.structureMap2 i = U₀.ι := by
    intro i
    induction i with
    | zero =>
        intro _
        refine ⟨⊤, ?_, locally_principal_top _, ?_, ?_, ?_, ?_⟩
        · rw [s.boundary5, Scheme.IdealSheafData.top_mul]
        · rw [BlowupSequence2.stage_map_zero]
          exact support_avoids_components_comap_iso s.isoZero J hnz
        · simp [Scheme.IdealSheafData.support_top]
        · rw [s.boundary_zero]
          simp
        · refine ⟨U₀.ι ≫ s.isoZero.inv, ?_⟩
          rw [BlowupSequence2.stage_map_zero, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    | succ i ih =>
        intro hi
        have hlt : i < s.length := hi
        obtain ⟨Q, hQ, hQMonic, hQDeg4, hQAux29, hQExtra, g, hg⟩ := ih hlt.le
        haveI : IsNoetherian (s.obj2 (i + 1)) := s.isNoetherian_modelOver (i + 1) hi
        have hb : isBlowup (s.stepMap2 i) (s.center i) := s.toBlowupSequence2.step_center_spec i hlt
        have hcomp : J.comap (s.structureMap2 (i + 1)) =
            (J.comap (s.structureMap2 i)).comap (s.stepMap2 i) := by
          rw [BlowupSequence2.stage_map_succ, Scheme.IdealSheafData.comap_comp]
        have hCenterSupport : ((s.center i).support : Set (s.obj2 i)) ⊆
            (s.structureMap2 i) ⁻¹' (J.support : Set X) := by
          intro y hy
          have h1 : y ∈ (s.ideal i).support :=
            Scheme.IdealSheafData.support_antitone (s.hIdealCenter i hlt) hy
          have h2 : y ∈ (J.comap (s.structureMap2 i)).support := by
            rw [hQ, ← SetLike.mem_coe, Scheme.IdealSheafData.support_mul,
              TopologicalSpace.Closeds.coe_sup]
            exact Or.inr h1
          exact Scheme.IdealSheafData.mem_support_comap_iff.mp h2
        refine ⟨Q.comap (s.stepMap2 i) * exceptionalIdeal (s.stepMap2 i) (s.center i),
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hcomp, hQ, Scheme.IdealSheafData.comap_mul, ← s.idealStep i hlt, mul_assoc]
        · exact (hQMonic.comap2 _).mul
            (locally_principal_of_cartier (exceptionalIdeal_isLocallyPrincipal hb))
        · rw [hcomp]
          exact controlled_transform_avoids_components divisor_support_avoids_components
            (s.stepMap2 i) (s.center i) hb 0 _ _ (by rw [pow_zero, one_mul]) hQDeg4
        · intro y hy
          rw [SetLike.mem_coe, ← SetLike.mem_coe, Scheme.IdealSheafData.support_mul,
            TopologicalSpace.Closeds.coe_sup, Set.mem_union] at hy
          rw [s.boundaryStep i hlt]
          have hStepMem : exceptionalIdeal (s.stepMap2 i) (s.center i) ∈
              (s.boundary i).map (strictTransformIdeal (s.stepMap2 i) (s.center i)) ++
                [exceptionalIdeal (s.stepMap2 i) (s.center i)] :=
            List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
          rcases hy with hy | hy
          · have hy' : s.stepMap2 i y ∈ ⋃ D ∈ s.boundary i, (D.support : Set (s.obj2 i)) :=
              hQAux29 (Scheme.IdealSheafData.mem_support_comap_iff.mp hy)
            obtain ⟨D, hD, hyMem⟩ := Set.mem_iUnion₂.mp hy'
            rcases preimage_support_subset_union (s.stepMap2 i) (s.center i) D hyMem with h | h
            · exact Set.mem_iUnion₂.mpr ⟨_, List.mem_append.mpr
                (Or.inl (List.mem_map.mpr ⟨D, hD, rfl⟩)), h⟩
            · exact Set.mem_iUnion₂.mpr ⟨_, hStepMem, h⟩
          · exact Set.mem_iUnion₂.mpr ⟨_, hStepMem, hy⟩
        · rw [s.boundaryStep i hlt]
          intro y hy
          obtain ⟨D', hD', hyMemD⟩ := Set.mem_iUnion₂.mp hy
          rw [BlowupSequence2.stage_map_succ, Set.mem_preimage, Scheme.Hom.comp_apply]
          rcases List.mem_append.mp hD' with hD' | hD'
          · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hD'
            have h1 := TotalTransform.strictTransform_support_subset_preimage (s.stepMap2 i)
              (s.center i) D hyMemD
            exact hQExtra (Set.mem_iUnion₂.mpr ⟨D, hD, h1⟩)
          · rw [List.mem_singleton] at hD'
            subst hD'
            rw [exceptional_ideal_eq_comap] at hyMemD
            exact hCenterSupport (Scheme.IdealSheafData.mem_support_comap_iff.mp hyMemD)
        · have hComapTop : (s.center i).comap g = ⊤ := by
            rw [Scheme.IdealSheafData.eq_top_iff_support_empty]
            ext u
            simp only [Set.mem_empty_iff_false, iff_false]
            intro hu
            have h1 := hCenterSupport (Scheme.IdealSheafData.mem_support_comap_iff.mp hu)
            have h2 : s.structureMap2 i (g u) = U₀.ι u := by
              rw [← Scheme.Hom.comp_apply, hg]
            rw [Set.mem_preimage, h2] at h1
            exact u.2 h1
          have hEffComap : isEffectiveCartierIdeal ((s.center i).comap g) := by
            rw [hComapTop]
            exact isCartier_top _
          obtain ⟨h', hh', -⟩ := hb.2 U₀.toScheme g hEffComap
          refine ⟨h', ?_⟩
          rw [BlowupSequence2.stage_map_succ, ← Category.assoc, hh', hg]
  obtain ⟨Q, hQ, hQMonic, hQLen, hQAux29, hQExtra, g, -⟩ := inv s.length le_rfl
  rw [htop, Scheme.IdealSheafData.mul_top] at hQ
  have hSmoothComp : Smooth (s.toBlowupSequence2.finalMap ≫ f) := by
    have := s.smooth_stage_structure_map s.length le_rfl
    rwa [ControlledBlowupSequence.stage_structure_map_def, ← BlowupSequence2.top_map_eq_stage_map_length] at this
  haveI : IsReduced s.toBlowupSequence2.top := reduced_of_smooth_map _ hSmoothComp
  have hB : IsSimpleNormalCrossings (s.toBlowupSequence2.finalMap ≫ f) (s.boundary s.length) := by
    have := s.snc_stages_of_noetherian hE s.length le_rfl
    rwa [ControlledBlowupSequence.stage_structure_map_def, ← BlowupSequence2.top_map_eq_stage_map_length] at this
  refine ⟨s.toBlowupSequence2, ?_, hSmoothComp, ?_, ?_⟩
  · obtain ⟨x, hx⟩ : ∃ x : X, x ∉ (J.support : Set X) := by
      by_contra hc
      push_neg at hc
      exact hSupportNe (Set.eq_univ_of_forall hc)
    exact ⟨g ⟨x, hx⟩⟩
  · rw [BlowupSequence2.top_map_eq_stage_map_length, hQ]
    refine cartier_of_locally_principal hQMonic ?_
    rw [← hQ]
    exact hQLen
  · have hsupp : (((s.boundary s.length).prod).support : Set s.toBlowupSequence2.top) =
        s.toBlowupSequence2.finalMap ⁻¹' (J.support : Set X) := by
      rw [support_list_prod, BlowupSequence2.top_map_eq_stage_map_length]
      refine Set.Subset.antisymm hQExtra ?_
      intro y hy
      apply hQAux29
      have h1 : y ∈ (J.comap (s.structureMap2 s.length)).support :=
        Scheme.IdealSheafData.mem_support_comap_iff.mpr hy
      rwa [hQ] at h1
    rw [preimage_ideal_eq_radical_of_support _ _ _ hsupp]
    exact radical_condition_of_divisor_list _ _ hB

end ArithmeticCore.Hyperbolic2.Log2
