/- Reading edition
Establishes flatness and surjectivity of coefficient covers under stage hypotheses,
controls orders along resolutions, and proves local properties of comparison maps between
blowup sequences.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.E.EmptyBoundaryOnSmoothSchemes
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.B.BlowupSequenceBaseChangeProperties
import R.AdditionalResults.N.NoetherianComponentsAndSchemeInstances
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.W.WeightedDerivativeIdealBasics
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.K.KrullDimensionDropForClosedSubsets
import R.AdditionalResults.R.RecursiveCoefficientSequenceCompatibility
import R.AdditionalResults.C.CoefficientCoverProjectionSurjectivity
import R.AdditionalResults.B.BlowupSequenceIsoFromCommonPullback
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.C.CoordinateCoverResolutionStageHypotheses
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.C.CoefficientCoverGeometryAndDimension
import R.AdditionalResults.C.CoverCenterGeometryConsequences
import R.AdditionalResults.M.MarkedSequencePullbackCompatibility
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ComponentAvoidanceInMarkedBlowups
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace CoordinateCoverStage

variable (hinv : IsoTransportAxioms) (A : ℕ → ResolutionAlgorithm.{u})
variable {P : ℕ → Prop}

theorem coefficient_ideal_eq_of_mult_one (T : ResolutionProblem.{u}) (hWitness : T.Valid3) (hm : T.mult = 1) :
    CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness = T.ideal := by
  have := hWitness.charZero
  have := hWitness.locallyOfFiniteType
  have := hWitness.smooth
  simp only [CoordinateCoverResolutionEquations.problemCoefficientIdeal, hm, SchemeGeometry.coefficient_ideal_def, SchemeGeometry.coefficient_weight_one,
    SchemeGeometry.weightedDerivIdeal_one_one]

theorem flat_coefficient_cover_projection2 (T : ResolutionProblem.{u}) (h : StageHypotheses2 P T) :
    AlgebraicGeometry.Flat (CoordinateCoverResolutionEquations.coefficientCoverProjection T h.valid) :=
  CoordinateCoverResolutionEquations.flat_coefficient_cover_projection T h.valid

private theorem coefficient_ideal_order_le_weight (htune : WeightedDerivativeIdealTheory.{u})
    (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (hSplit23 : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (hNonzero : (orderLocus T.ideal T.mult).Nonempty) :
    ∀ x : ↥T.scheme,
      orderAt (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness) x ≤ ((CoordinateCoverResolutionEquations.problemCoefficientWeight T : ℕ) : ℕ∞) := by
  have := hWitness.charZero
  have := hWitness.smooth
  have := hWitness.locallyOfFiniteType
  have hmax : HasMaximalOrder T.ideal T.mult :=
    ⟨(order_bounded_by_iff T.ideal T.mult).mpr hSplit23, hNonzero⟩
  have hFactorEq19 := htune.weighted_ideal_order_properties.order_bound T.base T.scheme T.structureMap2
    T.ideal T.mult hWitness.one_le_mult hmax (coefficientWeight2 T.mult) (one_le_coefficient_weight T.mult)
  have he0 : CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness = coefficientIdeal T.base T.structureMap2 T.ideal T.mult := rfl
  have he : CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness
      = weightedDerivativeIdeal T.base T.structureMap2 T.ideal T.mult (coefficientWeight2 T.mult) := by
    rw [he0, coefficient_ideal_def]
  have hm : CoordinateCoverResolutionEquations.problemCoefficientWeight T = coefficientWeight2 T.mult := rfl
  intro x
  rw [he, hm]
  exact (order_bounded_by_iff _ _).mp hFactorEq19 x

theorem surjective_coefficient_cover_projection (htune : WeightedDerivativeIdealTheory.{u}) (T : ResolutionProblem.{u}) (h : StageHypotheses2 P T) :
    AlgebraicGeometry.Surjective (CoordinateCoverResolutionEquations.coefficientCoverProjection T h.valid) :=
  CoordinateCoverResolutionEquations.coefficient_cover_projection_surjective T h.valid
    (CoefficientCoverGeometry.exists_adapted_coefficient_cover T h.valid
      (coefficient_ideal_order_le_weight htune T h.valid h.order_bound h.locusNonempty))

theorem IsLocallyOpenImmersion.comp_iso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [CategoryTheory.IsIso g] (hf : IsLocallyOpenImmersion f) :
    IsLocallyOpenImmersion (f ≫ g) := by
  intro x
  obtain ⟨U, hxU, hU⟩ := hf x
  have := hU
  refine ⟨U, hxU, ?_⟩
  rw [← Category.assoc]
  infer_instance

theorem IsLocallyOpenImmersion.iso_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) [CategoryTheory.IsIso f]
    (g : Y ⟶ Z) (hg : IsLocallyOpenImmersion g) :
    IsLocallyOpenImmersion (f ≫ g) := by
  have hsurj : Function.Surjective ⇑f.base := by
    intro y
    refine ⟨(CategoryTheory.inv f).base y, ?_⟩
    exact congrArg (fun m : Y ⟶ Y => m.base y) (CategoryTheory.IsIso.inv_hom_id f)
  intro x
  obtain ⟨U, hxU, hU⟩ := hg (f.base x)
  refine ⟨f ⁻¹ᵁ U, hxU, ?_⟩
  have : AlgebraicGeometry.IsOpenImmersion f := inferInstance
  have hrange : Set.range ((f ⁻¹ᵁ U).ι ≫ f).base = Set.range U.ι.base := by
    have h1 : Set.range ⇑((f ⁻¹ᵁ U).ι ≫ f).base
        = Set.range (⇑f.base ∘ ⇑(f ⁻¹ᵁ U).ι.base) := rfl
    rw [h1, Set.range_comp]
    simp only [AlgebraicGeometry.Scheme.Opens.range_ι]
    exact Set.image_preimage_eq _ hsurj
  obtain ⟨φ, hfac⟩ : ∃ φ : (f ⁻¹ᵁ U).toScheme ≅ U.toScheme,
      φ.hom ≫ U.ι = (f ⁻¹ᵁ U).ι ≫ f :=
    ⟨AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq ((f ⁻¹ᵁ U).ι ≫ f) U.ι hrange,
      AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange⟩
  have heq : (f ⁻¹ᵁ U).ι ≫ f ≫ g = φ.hom ≫ U.ι ≫ g := by
    rw [← Category.assoc, ← hfac, Category.assoc]
  rw [heq]
  have := hU
  infer_instance

private theorem locally_open_immersion_of_eq {W' W : Scheme.{u}} {f f' : W' ⟶ W}
    (h : f = f') (hf : IsLocallyOpenImmersion f') : IsLocallyOpenImmersion f := by
  subst h
  exact hf

theorem locally_open_immersion_pullback_comp {X' X : Scheme.{u}} {g : X' ⟶ X}
    (hg : IsLocallyOpenImmersion g) {t : BlowupSequence2 X'} {s : BlowupSequence2 X}
    (D : SequencePullbackData g t s) (i : ℕ) (hi : i ≤ t.length) :
    IsLocallyOpenImmersion (D.comp i hi) := by
  revert hi
  induction i with
  | zero =>
    intro hi
    exact locally_open_immersion_of_eq D.comp_zero_eq
      (IsLocallyOpenImmersion.iso_comp t.isoZero.hom (g ≫ s.isoZero.inv)
        (IsLocallyOpenImmersion.comp_iso g s.isoZero.inv hg))
  | succ n ih =>
    intro hi
    have hn : n < t.length := hi
    exact CoefficientCoverGeometry.locally_open_immersion_pullback_fst (D.pullback n hn) (ih hn.le)

theorem locally_open_immersion_cover_comp (T : ResolutionProblem.{u}) (h : StageHypotheses2 P T)
    (d : BlowupSequenceData T.scheme)
    (D : SequencePullbackData (CoordinateCoverResolutionEquations.coefficientCoverProjection T h.valid)
      (coverMarkedSequence hinv A T h.valid).toPrincipalization2.toBlowupSequence2 d.toBlowupSequence)
    (i : ℕ) (hi : i ≤ (coverMarkedSequence hinv A T h.valid).length) :
    IsLocallyOpenImmersion
      (D.comp i ((coverMarkedSequence hinv A T h.valid).le_principalization_length hi)) :=
  locally_open_immersion_pullback_comp
    (CoefficientCoverGeometry.cover_projection_locally_open T h.valid) D i
    ((coverMarkedSequence hinv A T h.valid).le_principalization_length hi)

theorem noetherian_blowup_sequence_obj (X : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X]
    (d : BlowupSequenceData X) (i : ℕ) (hi : i ≤ d.length) :
    AlgebraicGeometry.IsNoetherian (d.obj i) := by
  have hi' : i ≤ d.toBlowupSequence.length := by
    rw [BlowupSequenceData.toBlowupSequence_length]
    exact hi
  have h : AlgebraicGeometry.IsNoetherian (d.toBlowupSequence.obj2 i) :=
    noetherian_model_over d.toBlowupSequence i hi'
  rwa [BlowupSequenceData.toBlowupSequence_modelOver] at h

theorem locally_noetherian_cover_and_base (hCoverCenter : _root_.SchemeGeometry.CoverCenterHypotheses.{u}) (T : ResolutionProblem.{u})
    (h : StageHypotheses2 P T) (d : BlowupSequenceData T.scheme)
    (_hd : IsSequencePullback (CoordinateCoverResolutionEquations.coefficientCoverProjection T h.valid)
      (coverMarkedSequence hinv A T h.valid).toBlowupSequence d.toBlowupSequence) :
    (∀ i ≤ d.length, AlgebraicGeometry.IsLocallyNoetherian (d.obj i)) ∧
      ∀ i ≤ (coverMarkedSequence hinv A T h.valid).length,
        AlgebraicGeometry.IsLocallyNoetherian ((coverMarkedSequence hinv A T h.valid).obj i) := by
  have := h.valid.locallyOfFiniteType
  have := h.valid.valid6
  have : IsNoetherianRing ↑(CommRingCat.of T.base) := inferInstanceAs (IsNoetherianRing T.base)
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of T.base)) := inferInstance
  have : AlgebraicGeometry.IsNoetherian T.scheme :=
    noetherian_of_finite_type T.structureMap2
  have hValidBound := CoordinateCoverResolutionEquations.coefficient_cover_adapted T h.valid
    (hCoverCenter.standardGeometry T h.valid h.order_bound)
  have hvc : (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).Valid3 :=
    hCoverCenter.standardCondition T h.valid h.order_bound hValidBound
  have := hvc.locallyOfFiniteType
  have := hvc.valid6
  have : IsNoetherianRing ↑(CommRingCat.of (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).base) :=
    inferInstanceAs (IsNoetherianRing (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).base)
  have : AlgebraicGeometry.IsNoetherian
      (Spec (CommRingCat.of (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).base)) := inferInstance
  have : AlgebraicGeometry.IsNoetherian (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).scheme :=
    noetherian_of_finite_type (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).structureMap2
  constructor
  · intro i hi
    have := noetherian_blowup_sequence_obj T.scheme d i hi
    infer_instance
  · intro i hi
    have := noetherian_blowup_sequence_obj (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).scheme
      (coverMarkedSequence hinv A T h.valid).toBlowupSequenceData i hi
    infer_instance

theorem resolution_order_le_mult (hCoverCenter : _root_.SchemeGeometry.CoverCenterHypotheses.{u}) (T : ResolutionProblem.{u})
    (hWitness : T.Valid3) (hSplit23 : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (s : T.Resolution3) (i : ℕ) (hi : i ≤ s.length) (x : ↥(s.obj2 i)) :
    orderAt (s.ideal i) x ≤ (T.mult : ℕ∞) :=
  hCoverCenter.orderAt_le_mult_at_resolution_stage T hWitness hSplit23 s i hi x

private theorem pushforward_inv_eq_comap_hom {X Y : Scheme.{u}} (φ : X ≅ Y)
    (J : Y.IdealSheafData) :
    pushforwardIdeal φ.inv J = J.comap φ.hom := by
  have h1 : (pushforwardIdeal φ.inv J).comap φ.inv = J :=
    comap_map_of_closed_immersion φ.inv J
  have h2 : ((pushforwardIdeal φ.inv J).comap φ.inv).comap φ.hom = pushforwardIdeal φ.inv J := by
    rw [← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id, Scheme.IdealSheafData.comap_id]
  calc pushforwardIdeal φ.inv J = ((pushforwardIdeal φ.inv J).comap φ.inv).comap φ.hom := h2.symm
    _ = J.comap φ.hom := by rw [h1]

theorem standard_and_dim_eq_on_ker_subscheme (T : ResolutionProblem.{u}) (hWitness : T.Valid3) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
    [AlgebraicGeometry.IsClosedImmersion e] (hq : e ≫ T.structureMap2 = q)
    (J : Y.IdealSheafData) (hIndexJ : (T.subst Y q J []).Valid3)
    (ε : Y ⟶ (Scheme.Hom.ker e).subscheme)
    (hε : ε ≫ (Scheme.Hom.ker e).subschemeι = e) :
    (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.structureMap2) (pushforwardIdeal ε J) []).Valid3 ∧
      (T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.structureMap2) (pushforwardIdeal ε J) []).dim
        = (T.subst Y q J []).dim := by
  have : CategoryTheory.Mono ((Scheme.Hom.ker e).subschemeι) := inferInstance
  have hEpsEq : ε = (kerSubschemeIso e).inv := by
    apply (CategoryTheory.cancel_mono ((Scheme.Hom.ker e).subschemeι)).mp
    rw [hε, ker_subscheme_iso_inv_comp]
  subst hEpsEq
  have hqSmooth : AlgebraicGeometry.Smooth q := by
    have h := hIndexJ.smooth
    rwa [ResolutionProblem.subst_structure_map] at h
  have hqLocFinType : AlgebraicGeometry.LocallyOfFiniteType q := by
    have h := hIndexJ.locallyOfFiniteType
    rwa [ResolutionProblem.subst_structure_map] at h
  have hqQuasiCompact : AlgebraicGeometry.QuasiCompact q := by
    have h := hIndexJ.valid6
    rwa [ResolutionProblem.subst_structure_map] at h
  have hJProp3 : SupportContainsNoComponent J := by
    have h := hIndexJ.ideal_ne_zero
    rwa [ResolutionProblem.subst_ideal] at h
  have hFactorEq19 : (Scheme.Hom.ker e).subschemeι ≫ T.structureMap2
      = (kerSubschemeIso e).hom ≫ q := by
    rw [← hq, ← Category.assoc, ker_subscheme_iso_hom_comp]
  have hKerCompSmooth : AlgebraicGeometry.Smooth
      ((Scheme.Hom.ker e).subschemeι ≫ T.structureMap2) := by
    rw [hFactorEq19]
    infer_instance
  have hKerCompLocFinType : AlgebraicGeometry.LocallyOfFiniteType
      ((Scheme.Hom.ker e).subschemeι ≫ T.structureMap2) := by
    rw [hFactorEq19]
    infer_instance
  have hKerCompQuasiCompact : AlgebraicGeometry.QuasiCompact
      ((Scheme.Hom.ker e).subschemeι ≫ T.structureMap2) := by
    rw [hFactorEq19]
    infer_instance
  have hnz : SupportContainsNoComponent (pushforwardIdeal (kerSubschemeIso e).inv J) := by
    rw [pushforward_inv_eq_comap_hom (kerSubschemeIso e) J]
    exact support_avoids_components_comap_iso (kerSubschemeIso e) J hJProp3
  have hdim : schemeDimNat ((Scheme.Hom.ker e).subscheme) = schemeDimNat Y := by
    rw [schemeDimNat_eq, schemeDimNat_eq,
      krull_dim_eq_of_homeomorph (Scheme.homeoOfIso (kerSubschemeIso e))]
  exact ⟨⟨hWitness.charZero, hKerCompLocFinType, hnz, hWitness.one_le_mult, hKerCompQuasiCompact, hKerCompSmooth,
    simple_normal_crossings_nil_of_smooth ((Scheme.Hom.ker e).subschemeι ≫ T.structureMap2)⟩, hdim⟩

end CoordinateCoverStage

end SchemeGeometry

end
