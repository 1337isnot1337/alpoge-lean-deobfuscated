/- Reading edition
Shows relative Faltings height is bounded by g plus ε times log discriminant plus a
constant, combining level structure field bounds with root discriminant and theta ideal
facts.
-/

module
public import P.AbelianHeights.R.RelativeHeightConductorAssembly
public import P.AbelianHeights.I.ImportedModelInvariants
public import P.AbelianHeights.R.RootDiscriminantBoundAssemblyPart2
public import P.AbelianHeights.D.DifferentialModelBaseChange
public import P.AbelianHeights.E.EmbeddingSumBaseChange
public import P.AbelianHeights.R.RelativeHeightBaseChangeLowerBound
public import P.AbelianHeights.L.LocalLogNormBaseChangeScaling
public import P.AbelianHeights.L.LocalSumBaseChange
public import P.AbelianHeights.I.IntegralFunctionsAreConstants
public import P.AbelianHeights.A.AbelianFunctionFieldTranscendenceDegree
public import P.AbelianHeights.H.HolomorphicImpliesStrictDifferentiability
public import P.AbelianHeights.F.FunctionFieldEvaluationOnAbelianVarieties
public import P.AbelianHeights.A.AbelianFunctionLocalHolomorphy
public import P.AbelianHeights.S.SectionValuesAtComplexPoints
public import P.AbelianHeights.A.AffineTranslationAndTangentDetection
public import P.AbelianHeights.R.RationalThetaRepresentationAssembly
public import P.AbelianHeights.T.ThetaRelationIdealScalarDescent
public import P.AbelianHeights.D.DiscriminantBoundFromNormalizedModel
public import P.AbelianHeights.A.AbelianAffineSectionDomain
public import P.AbelianHeights.T.TranscendenceDegreeReduction
public import P.AbelianHeights.A.AffineChartCriteriaForAbelianVarieties
public import P.AbelianHeights.S.SectionValueRestrictionLemmas
public import P.AbelianHeights.I.InvertibleDerivativeFromSeparatingSections

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

theorem rel_height_conductor_bound_of_inputs (hθ : formHeightDiscriminantBound) (h₁ : levelStructureFieldBound) (hb : ThetaRatioFunctionExpansion)
    (hgen : FunctionsAreThetaRatios) (hD : uniformizationHitsOpens) (hT : rootDiscriminantBound)
    (hL : thetaDifferentiableLine) (hP : thetaIdealPrime) (hN : baseCoordNotInIdeal)
    (hH : thetaIdealHomogeneous) : relHeightConductorBound :=
  relHeight_conductor_bound_full hθ h₁ hb hgen hD hT hL hP hN hH function_field_local_holomorphic
    section_separation_holds complex_affine_sections_domain function_field_trdeg_le_dim
    complex_affine_trdeg_reduction holomorphic_hasStrictFDeriv exists_section_detecting_tangent
    local_sections_invertible_derivative affine_chart_criteria_reduction section_values_linear_independent
    uniformization_linear_relation theta_representation_assembly differential_model_base_change
    sum_embeddings_baseChange finLogNorm_base_change_scale local_sum_base_change
    rel_height_base_change_of_parts discr_bound_of_normalized integral_mem_range_algebraMap
    assemble_theta_ideal_definition

theorem rel_height_conductor_bound2 (hθ : formHeightDiscriminantBound) (h₁ : levelStructureFieldBound) (hb : ThetaRatioFunctionExpansion)
    (hgen : FunctionsAreThetaRatios) (hD : uniformizationHitsOpens) : relHeightConductorBound :=
  rel_height_conductor_bound_of_inputs hθ h₁ hb hgen hD root_discriminant_bound theta_differentiable_line
    thetaIdeal_isPrime baseCoord_not_mem_thetaIdeal thetaIdeal_homogeneous

end ArithmeticCore.AbelianHeights2
