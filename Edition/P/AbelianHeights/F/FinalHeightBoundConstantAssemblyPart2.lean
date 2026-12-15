/- Reading edition
Combines theta nondegeneracy, Siegel reduction, quartic normalisation and torsion field
estimates to prove Faltings height bounds with explicit level and error constants, first
conditionally and then unconditionally.
-/

import P.Arithmetic.E.ExplicitConeAndHeightWitnessesPart2
import P.AbelianHeights.T.ThetaModelHeightBoundAssembly
import P.AbelianHeights.T.ThetaNormalizationHeightAssemblyPart2
import P.AbelianHeights.H.HermiteProductBoundBySchurInduction
import P.AbelianHeights.M.MinkowskiReductionOfPositiveForms
import P.AbelianHeights.S.SiegelReductionWithCappedConstant
import P.AbelianHeights.T.ThetaFrameMinorAtPrescribedLevel
import P.AbelianHeights.C.CongruenceLevelBoundAssembly
import P.AbelianHeights.R.ReducedThetaConstantEstimates
import P.AbelianHeights.E.ExplicitThetaLevelConstantsPart2
import P.AbelianHeights.T.ThetaIdealRationalityAndBaseChange
import P.AbelianHeights.T.ThetaCharacteristicNonvanishing
import P.Periods.T.TorsionFieldFaltingsInstance
import P.Periods.T.TorsionFieldThetaConstruction
import P.AbelianHeights.F.FinitePlaceNormsAndHeightIndependencePart2
import P.AbelianHeights.E.ExplicitConstantBoundsAssemblyPart2
import P.Periods.E.ExplicitBoundsBelowAckermannPart2
import P.AbelianHeights.T.ThetaDoubleLevelPeriodShift
import P.Periods.T.ThetaRealizationResultsPart2
import P.Periods.U.UniformThetaBoundsAndPointSeparation
import P.Periods.T.ThetaRelationDegreeBound
import P.Periods.L.LocalThetaLinearCombinations
import P.Periods.T.ThetaRatioFunctionFieldRepresentation

namespace ArithmeticCore.AbelianHeights2

open FaltingsHeightBounds

theorem theta_nondegeneracy_level_holds :
    ThetaNondegeneracyLevel (fun g => 4 * PeriodLatticeRealization.reductionConstant g) PeriodLatticeRealization.thetaRelationCountingBound
      (fun g _ => 1 / 16 * (1 / (2 * (g + 1).factorial)) ^ g) := by
  intro g
  refine ⟨by unfold PeriodLatticeRealization.reductionConstant; positivity, fun M hM hd => ?_⟩
  have hL : PeriodLatticeRealization.reductionConstant g ≤ M := Nat.le_of_dvd hM ((dvd_mul_left _ _).trans hd)
  have h₄ : 4 ∣ M := (dvd_mul_right _ _).trans hd
  have h₂ : Even M := even_iff_two_dvd.2 (.trans (by decide) h₄)
  exact ⟨by positivity, PeriodLatticeRealization.theta_null_det_lower_bound hL h₂,
    PeriodLatticeRealization.uniform_degree_bound_theta_relation hM h₄, PeriodLatticeRealization.theta_coords_separate_points hM h₂⟩

theorem complex_theta_ideal_in_base_change (g : ℕ) :
    0 < PeriodLatticeRealization.levelBound5 g ∧ ∀ M : ℕ, 0 < M → PeriodLatticeRealization.levelBound5 g ∣ M →
      ComplexThetaIdealInBaseChange g M :=
  ⟨scaled_growth_parameter_pos g, fun _ hM hd _ hτ L _ _ i y hy hζ =>
    (theta_ideal_defined_over_of_embedding hM hd hτ L i y hy hζ).ge⟩

theorem siegel_reduction_constant_holds2 : SiegelReductionConstant siegelDomainConstant :=
  siegel_domain_constant_spec minkowski_product_bound_holds exists_reduced_form_bound
    siegel_reduction_min_half_constant

theorem quartic_ref_normalization_holds {k : ℕ → ℕ} (hk : HomogeneousDegreeSeparates k)
    {m : ℕ → ℕ → ℕ → ℕ} (hm : TorsionVanishingLevel m) {B : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → JacobianNonvanishingOnSiegel g (siegelDomainConstant g) M)
    {thetaLevel2 : ℕ → ℕ} (hHeightPos3 : ∀ g, 0 < thetaLevel2 g ∧ ContinuousThetaTransformAtLevel g 2 (thetaLevel2 g))
    {setFamily : ℕ → ℕ} (hKs : ∀ g, 0 < setFamily g ∧ TransformDeterminantNormalized g (setFamily g))
    {jacobianLevel : ℕ → ℕ} {levelExponent : ℕ → ℕ → ℕ} (hJacobianLevel : JacobianIntegralityLevel jacobianLevel levelExponent) :
    HasQuarticRefNormalization (quarticNormalizationLevel k m frameLevel B
      (fun g => decayThreshold g (siegelDomainConstant g)) thetaLevel2 setFamily PeriodLatticeRealization.levelBound5 jacobianLevel) levelExponent :=
  has_quartic_normalization_of_inputs PeriodLatticeRealization.combined_theta_realization_results.2.2.1 PeriodLatticeRealization.combined_theta_realization_results.2.2.2.2.2.1
    PeriodLatticeRealization.combined_theta_realization_results.2.2.2.2.1 ThetaNonvanishing3.theta_values_not_all_zero
    ThetaNonvanishing3.theta_derivatives_linearIndependent hk hm
    (frame_level_spec minkowski_product_bound_holds exists_reduced_form_bound
      siegel_reduction_min_half_constant theta_frame_bound_at_threshold
      congruence_level_bound_assembly)
    siegel_reduction_constant_holds2 hB
    (fun g _ hM => theta_constant_bounds_at_threshold g (siegelDomainConstant g) (siegel_reduction_constant_holds2 g).1 _ hM)
    hHeightPos3 hKs complex_theta_ideal_in_base_change hJacobianLevel


noncomputable def finalModulusLevel (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (B thetaLevel2 setFamily jacobianLevel : ℕ → ℕ) (g : ℕ) : ℕ :=
  quarticNormalizationLevel k m frameLevel B
      (fun g => decayThreshold g (siegelDomainConstant g)) thetaLevel2 setFamily PeriodLatticeRealization.levelBound5 jacobianLevel g *
    (4 * PeriodLatticeRealization.reductionConstant g) * PeriodLatticeRealization.levelBound5 g

noncomputable def thetaFrameLowerConstant (g _M : ℕ) : ℝ := 1 / 16 * (1 / (2 * (g + 1).factorial)) ^ g

theorem faltings_height_bound_conditional {k : ℕ → ℕ} (hk : HomogeneousDegreeSeparates k)
    {m : ℕ → ℕ → ℕ → ℕ} (hm : TorsionVanishingLevel m) {B : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → JacobianNonvanishingOnSiegel g (siegelDomainConstant g) M)
    {thetaLevel2 : ℕ → ℕ} (hHeightPos3 : ∀ g, 0 < thetaLevel2 g ∧ ContinuousThetaTransformAtLevel g 2 (thetaLevel2 g))
    {setFamily : ℕ → ℕ} (hKs : ∀ g, 0 < setFamily g ∧ TransformDeterminantNormalized g (setFamily g))
    {jacobianLevel : ℕ → ℕ} {levelExponent : ℕ → ℕ → ℕ} (hJacobianLevel : JacobianIntegralityLevel jacobianLevel levelExponent) :
    faltingsHeightBoundWith
        (fun g n => ArithmeticCore.Effective.EffectiveHeightBounds3.explicitDepthIndex g n *
          (finalModulusLevel k m B thetaLevel2 setFamily jacobianLevel g * finalModulusLevel k m B thetaLevel2 setFamily jacobianLevel g))
        (fun g n M d => ArithmeticCore.Effective.EffectiveHeightBounds3.explicitHeightError g n M d +
          ⌈thetaHeightConstant levelExponent PeriodLatticeRealization.thetaRelationCountingBound thetaFrameLowerConstant g M d⌉₊) ∧
      regularModelFiniteHeight :=
  ⟨theta_height_with_model_data ArithmeticCore.Effective.EffectiveHeightBounds3.explicit_height_bound
    (has_theta_model_data_of_parts (quartic_ref_normalization_holds hk hm hB hHeightPos3 hKs hJacobianLevel)
      theta_nondegeneracy_level_holds (R := PeriodLatticeRealization.levelBound5) scaled_growth_parameter_pos
      fun _ _ hM hd => constant_functions_rational hM hd),
    exists_regular_theta_model_finite_height⟩

theorem regular_model_height_conditional {k : ℕ → ℕ} (hk : HomogeneousDegreeSeparates k)
    {m : ℕ → ℕ → ℕ → ℕ} (hm : TorsionVanishingLevel m) {B : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → JacobianNonvanishingOnSiegel g (siegelDomainConstant g) M)
    {thetaLevel2 : ℕ → ℕ} (hHeightPos3 : ∀ g, 0 < thetaLevel2 g ∧ ContinuousThetaTransformAtLevel g 2 (thetaLevel2 g))
    {setFamily : ℕ → ℕ} (hKs : ∀ g, 0 < setFamily g ∧ TransformDeterminantNormalized g (setFamily g))
    {jacobianLevel : ℕ → ℕ} {levelExponent : ℕ → ℕ → ℕ} (hJacobianLevel : JacobianIntegralityLevel jacobianLevel levelExponent) :
    HeightBoundWithRegularModels (heightBoundConstant
      (fun g n => ArithmeticCore.Effective.EffectiveHeightBounds3.explicitDepthIndex g n *
        ((quarticNormalizationLevel k m frameLevel B
            (fun g => decayThreshold g (siegelDomainConstant g)) thetaLevel2 setFamily PeriodLatticeRealization.levelBound5 jacobianLevel g *
            (4 * PeriodLatticeRealization.reductionConstant g) * PeriodLatticeRealization.levelBound5 g) *
          (quarticNormalizationLevel k m frameLevel B
            (fun g => decayThreshold g (siegelDomainConstant g)) thetaLevel2 setFamily PeriodLatticeRealization.levelBound5 jacobianLevel g *
            (4 * PeriodLatticeRealization.reductionConstant g) * PeriodLatticeRealization.levelBound5 g)))
      (fun g n M d => ArithmeticCore.Effective.EffectiveHeightBounds3.explicitHeightError g n M d +
        ⌈thetaHeightConstant levelExponent PeriodLatticeRealization.thetaRelationCountingBound thetaFrameLowerConstant g M d⌉₊)
      torsionFieldDegreeBound2 discriminantErrorTerm) :=
  height_bound_with_regular_models ArithmeticCore.Effective.EffectiveHeightBounds3.explicit_height_bound
    (quartic_ref_normalization_holds hk hm hB hHeightPos3 hKs hJacobianLevel) theta_nondegeneracy_level_holds scaled_growth_parameter_pos
    (fun _ _ hM hd => constant_functions_rational hM hd) PeriodLatticeRealization.torsion_field_instance_holds
    PeriodLatticeRealization.exists_local_theta_linear_combination PeriodLatticeRealization.theta_ratio_representation PeriodLatticeRealization.exists_point_in_open_near
    exists_regular_model_finite_height regular_model_height_independent

theorem torsion_field_height_bound_holds :
    TorsionFieldHeightBound (fun g n => 8 * ArithmeticCore.Effective.EffectiveHeightBounds3.explicitDepthIndex (8 * g) n)
      (fun g M d => FieldOfDefinitionBounds.torsionFieldDegreeBound (g + M + d))
      (torsionHeightConstant ArithmeticCore.Effective.EffectiveHeightBounds3.explicitHeightError
        (fun g M d => FieldOfDefinitionBounds.torsionFieldDegreeBound (g + M + d)) fun D _ => discriminantFactorialTerm D) :=
  torsion_field_height_bound ArithmeticCore.Effective.EffectiveHeightBounds3.explicit_height_bound
    PeriodLatticeRealization.torsion_field_theta_construction

theorem theta_even_level_translate_holds : thetaEvenLevelEquivTranslate :=
  theta_even_level_from_level_two PeriodLatticeRealization.combined_theta_realization_results.2.2.2.2.2.1 ThetaNonvanishing3.theta_values_not_all_zero

theorem faltings_height_bound_specialized {k : ℕ → ℕ} (hk : HomogeneousDegreeSeparates k)
    {m : ℕ → ℕ → ℕ → ℕ} (hm : TorsionVanishingLevel m)
    {jacobianLevel : ℕ → ℕ} {levelExponent : ℕ → ℕ → ℕ} (hJacobianLevel : JacobianIntegralityLevel jacobianLevel levelExponent) :
    faltingsHeightBoundWith
        (fun g n => ArithmeticCore.Effective.EffectiveHeightBounds3.explicitDepthIndex g n *
          (finalModulusLevel k m reductionLevelBound (fun _ => 4) (fun _ => 12) jacobianLevel g *
            finalModulusLevel k m reductionLevelBound (fun _ => 4) (fun _ => 12) jacobianLevel g))
        (fun g n M d => ArithmeticCore.Effective.EffectiveHeightBounds3.explicitHeightError g n M d +
          ⌈thetaHeightConstant levelExponent PeriodLatticeRealization.thetaRelationCountingBound thetaFrameLowerConstant g M d⌉₊) ∧
      regularModelFiniteHeight :=
  faltings_height_bound_conditional hk hm (B := reductionLevelBound) level_bound_holds
    theta_bound_level_two_four
    (theta_bound_level_twelve theta_even_level_translate_holds ThetaNonvanishing3.theta_values_not_all_zero) hJacobianLevel

theorem regular_model_height_specialized {k : ℕ → ℕ} (hk : HomogeneousDegreeSeparates k)
    {m : ℕ → ℕ → ℕ → ℕ} (hm : TorsionVanishingLevel m)
    {jacobianLevel : ℕ → ℕ} {levelExponent : ℕ → ℕ → ℕ} (hJacobianLevel : JacobianIntegralityLevel jacobianLevel levelExponent) :
    HeightBoundWithRegularModels (heightBoundConstant
      (fun g n => ArithmeticCore.Effective.EffectiveHeightBounds3.explicitDepthIndex g n *
        ((quarticNormalizationLevel k m frameLevel reductionLevelBound
            (fun g => decayThreshold g (siegelDomainConstant g)) (fun _ => 4) (fun _ => 12)
            PeriodLatticeRealization.levelBound5 jacobianLevel g *
            (4 * PeriodLatticeRealization.reductionConstant g) * PeriodLatticeRealization.levelBound5 g) *
          (quarticNormalizationLevel k m frameLevel reductionLevelBound
            (fun g => decayThreshold g (siegelDomainConstant g)) (fun _ => 4) (fun _ => 12)
            PeriodLatticeRealization.levelBound5 jacobianLevel g *
            (4 * PeriodLatticeRealization.reductionConstant g) * PeriodLatticeRealization.levelBound5 g)))
      (fun g n M d => ArithmeticCore.Effective.EffectiveHeightBounds3.explicitHeightError g n M d +
        ⌈thetaHeightConstant levelExponent PeriodLatticeRealization.thetaRelationCountingBound thetaFrameLowerConstant g M d⌉₊)
      torsionFieldDegreeBound2 discriminantErrorTerm) :=
  regular_model_height_conditional hk hm (B := reductionLevelBound)
    level_bound_holds theta_bound_level_two_four
    (theta_bound_level_twelve theta_even_level_translate_holds ThetaNonvanishing3.theta_values_not_all_zero) hJacobianLevel

theorem faltings_height_bound_unconditional :
    faltingsHeightBoundWith
        (fun g n => ArithmeticCore.Effective.EffectiveHeightBounds3.explicitDepthIndex g n *
          (finalModulusLevel PeriodLatticeRealization.thetaDimensionLevelTwo PeriodLatticeRealization.productLevel reductionLevelBound
              (fun _ => 4) (fun _ => 12) PeriodLatticeRealization.thetaLevelBound g *
            finalModulusLevel PeriodLatticeRealization.thetaDimensionLevelTwo PeriodLatticeRealization.productLevel reductionLevelBound
              (fun _ => 4) (fun _ => 12) PeriodLatticeRealization.thetaLevelBound g))
        (fun g n M d => ArithmeticCore.Effective.EffectiveHeightBounds3.explicitHeightError g n M d +
          ⌈thetaHeightConstant PeriodLatticeRealization.separationFactorialBound PeriodLatticeRealization.thetaRelationCountingBound
            thetaFrameLowerConstant g M d⌉₊) ∧
      regularModelFiniteHeight :=
  faltings_height_bound_specialized PeriodLatticeRealization.explicit_bounds_computable_ackermann.1.1 PeriodLatticeRealization.explicit_bounds_computable_ackermann.1.2.1
    PeriodLatticeRealization.explicit_bounds_computable_ackermann.1.2.2

theorem regular_model_height_unconditional :
    HeightBoundWithRegularModels (heightBoundConstant
      (fun g n => ArithmeticCore.Effective.EffectiveHeightBounds3.explicitDepthIndex g n *
        ((quarticNormalizationLevel PeriodLatticeRealization.thetaDimensionLevelTwo PeriodLatticeRealization.productLevel
            frameLevel reductionLevelBound
            (fun g => decayThreshold g (siegelDomainConstant g)) (fun _ => 4) (fun _ => 12)
            PeriodLatticeRealization.levelBound5 PeriodLatticeRealization.thetaLevelBound g *
            (4 * PeriodLatticeRealization.reductionConstant g) * PeriodLatticeRealization.levelBound5 g) *
          (quarticNormalizationLevel PeriodLatticeRealization.thetaDimensionLevelTwo PeriodLatticeRealization.productLevel
            frameLevel reductionLevelBound
            (fun g => decayThreshold g (siegelDomainConstant g)) (fun _ => 4) (fun _ => 12)
            PeriodLatticeRealization.levelBound5 PeriodLatticeRealization.thetaLevelBound g *
            (4 * PeriodLatticeRealization.reductionConstant g) * PeriodLatticeRealization.levelBound5 g)))
      (fun g n M d => ArithmeticCore.Effective.EffectiveHeightBounds3.explicitHeightError g n M d +
        ⌈thetaHeightConstant PeriodLatticeRealization.separationFactorialBound PeriodLatticeRealization.thetaRelationCountingBound
          thetaFrameLowerConstant g M d⌉₊)
      torsionFieldDegreeBound2 discriminantErrorTerm) :=
  regular_model_height_specialized PeriodLatticeRealization.explicit_bounds_computable_ackermann.1.1 PeriodLatticeRealization.explicit_bounds_computable_ackermann.1.2.1
    PeriodLatticeRealization.explicit_bounds_computable_ackermann.1.2.2

end ArithmeticCore.AbelianHeights2
