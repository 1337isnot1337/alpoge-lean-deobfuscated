/- Reading edition
Builds explicit natural-number bound functions from elimination, Siegel and cone height
constants, shows each satisfies its validity predicate, and concludes that a computable
effective bound exists under computability hypotheses.
-/

module
public import P.AbelianHeights.P.PolynomialLevelBoundTransfer
public import P.AbelianHeights.W.WittEliminationBound
public import P.AbelianHeights.E.ExplicitWittHeightBound
public import P.AbelianHeights.S.SizedPresentationJacobianBounds
public import P.AbelianHeights.B.BoundedIntegerPolynomialSizes
public import P.AbelianHeights.C.CotangentRealizationBound
public import P.AbelianHeights.E.ExplicitConstantHeightContradiction
public import P.AbelianHeights.C.ConeBoundedComputableAssembly
public import P.AbelianHeights.C.ConeFrameHeightBound
public import P.AbelianHeights.C.ConeDiscriminantBound
public import P.AbelianHeights.B.BalancedScalingWithFixedConstant
public import P.AbelianHeights.I.IntegralTupleScalingHeightBound
public import P.AbelianHeights.P.PrimitiveGeneratorHeightBound
public import P.AbelianHeights.S.SeparatedEmbeddingTargetBounds
public import P.AbelianHeights.U.UniformPowerBezoutHeightBounds
public import P.AbelianHeights.E.ExplicitArchimedeanConeBound
public import P.AbelianHeights.P.PrimitiveElementCoefficientBound
public import P.AbelianHeights.E.ExplicitPowerBasisHeightBounds
public import P.AbelianHeights.W.WeightedConeScalingAndDegreeBounds
public import P.AbelianHeights.U.UniformWittRelationElimination
public import P.AbelianHeights.W.WittLiftNormResultants
public import P.AbelianHeights.C.ConeChartHeightBounds
public import P.AbelianHeights.P.PrimitiveElementCoefficientBounds
public import P.AbelianHeights.H.HeightBoundsForPolynomialValues
public import P.AbelianHeights.R.ReplicatedSquareHeightBounds
public import P.AbelianHeights.E.ExplicitUniformHeightBoundAssembly
public import P.AbelianHeights.U.UniformPowerBasisTransitionBounds
public import P.AbelianHeights.U.UniformChartNormRatioHeightBound
public import P.AbelianHeights.N.NumeratorBoundWithSharedConstant
public import P.AbelianHeights.E.ExplicitChartBoundAssembly
public import P.AbelianHeights.C.CotangentEquationIdealSaturation
public import P.AbelianHeights.C.ChartEncodingEquationEquivalence
public import P.AbelianHeights.C.ComputableTowerBoundForAtlasEquations
public import P.AbelianHeights.W.WittLiftFrobeniusRelation
public import P.AbelianHeights.A.AtlasEvaluationNonvanishingAtPrime
public import P.AbelianHeights.C.ComputableIntegralityHeightConstant
public import P.AbelianHeights.R.RationalBezoutEncodingData
public import P.AbelianHeights.S.ScaledChartSpecializationIdentities
public import P.AbelianHeights.C.ComputableWeightedConeDegreeBound
public import P.AbelianHeights.E.EventualFrameHeightUpperAssembly
public import P.AbelianHeights.C.ComputableEffectiveBoundChain
public import P.AbelianHeights.C.ComputableThetaHeightBound
public import P.AbelianHeights.E.ExplicitArithmeticBoundFunctions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

def shiftedDegreeBound (G : ℕ → ℕ) (s : ℕ) : ℕ := G (2 * s) + 1

def combinedSizeBound (G : ℕ → ℕ) (s : ℕ) : ℕ := G (2 * s) + (G (2 * s) + 1) * s

def eliminationBound3 (B G : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  cotangentHeightThreshold B (wittDeltaExponentBound (shiftedDegreeBound G))
    (wittMultiplierWeightBound (shiftedDegreeBound G) (combinedSizeBound G))
    (fun _ _ => 0) weightedSumBound (fun _ => 0) affineWeightBound

def composedEliminationBound (B G G₁ G₂ : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  polyFamilyHeightThreshold (localCotangentSizeBound G₁ G₂ (shiftedDegreeBound G))
    (eliminationBound3 B G)

def coneHeightConstant (N _n a a' : ℕ) : ℕ :=
  assembledHeightBound homogenizationBound
    (ConeHeightBounds.bound degreeShiftBound shiftedSquareBound
      quadraticLinearBound archimedeanSizeBound discriminantGrowthBound)
    (combinedHeightBound3 integralityBound2 minpolyHeightBound)
    (fun N => chartScaledBound (minpolyHeightBound N) N) factorialPowerBound3
    (fun N => totalLiftBound N (factorialSumBound N) (tripleSquareBound N)
      (heightConstant5 N) (discriminantGrowthBound N))
    (chartCoefficientBound minpolyHeightBound)
    (fun N => pairPolynomialBound (N, minpolyHeightBound N))
    (fun N _ => fourierCoefficientBound2 minpolyHeightBound N) linearOffsetBound N a a'

def effectiveBound (B G G₁ G₂ : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  coneHeightOffset (composedEliminationBound B G G₁ G₂) equationSizeBound
    doubledWittDegreeBound (fun _ _ => 0) (fun n => 2 * (n + 1)) coneHeightConstant
    homogenizationBound

theorem coneHeight_bound_valid :
    MarkedPointHeightBoundsWith (fun n => 2 * (n + 1)) coneHeightConstant :=
  explicit_chart_bound_assembly _ _ _ _ _ _ _ _ _ _ cone_height_bound_holds
    (scaled_chart_height_bound _ _ _ _ _ separated_embedding_primitive_bound
      balanced_scaling_explicit_constant uniform_power_bezout_height_bound
      weighted_bound_explicit discriminant_bound_of_cone)
    (primitive_element_size_bound _ _ power_basis_coefficient_bound
      explicit_power_basis_height_bound)
    (height_bound_of_bound_function _ explicit_power_basis_height_bound)
    (replicated_square_height_bounds _ _ _ _ _ _ exists_primitive_generator_bounded_height
      integral_tuple_scaling_height_bound heightConstant_bound_holds weighted_bound_explicit
      discriminant_bound_of_cone)
    (uniform_height_bound_explicit _ _ power_basis_coefficient_bound
      explicit_power_basis_height_bound)
    (uniform_transition_bound_of_coeffs _ explicit_power_basis_height_bound) ratio_bezout_encoding_exists
    (uniform_norm_ratio_bound_of_coeff_bound _ explicit_power_basis_height_bound) numerator_bound_holds
    integral_specialization_assembly

theorem composedBound_valid {B G G₁ G₂ : ℕ → ℕ} (hB : ArithmeticCore.uniformIntegerVanishing B)
    (hS : ArithmeticCore.Specialization12.BoundedSaturationMembership G) (hHomProperty : ArithmeticCore.Specialization12.RationalToIntegralSolution G₂)
    (hDiscrAux : ArithmeticCore.FrobeniusProjectiveFiltration.Vojta.sharpWitnessExists G₁) :
    heightGapBound (composedEliminationBound B G G₁ G₂) := by
  have hM := level_bound_doubling_transfer mem_saturation_of_vanishing G hS
  have hMAux := witt_elimination_bound _ _ hM
  have hL := explicit_witt_height_bound B _ _ _ _ _ _ hB hMAux uniform_witt_elimination_bounds
  have hT := integer_relation_bounded G₁ G₂ _ _ hDiscrAux exists_bounded_presentation2 hM hHomProperty
  exact cotangent_realization_bound_of_inputs _ _ hT hL

theorem effectiveBound_valid {B G G₁ G₂ : ℕ → ℕ} (hB : ArithmeticCore.uniformIntegerVanishing B)
    (hS : ArithmeticCore.Specialization12.BoundedSaturationMembership G) (hHomProperty : ArithmeticCore.Specialization12.RationalToIntegralSolution G₂)
    (hDiscrAux : ArithmeticCore.FrobeniusProjectiveFiltration.Vojta.sharpWitnessExists G₁) :
    RegularFunctionHeightBoundWith (effectiveBound B G G₁ G₂) :=
  explicit_height_bound_holds2 _ _ _ _ _ _ _ (composedBound_valid hB hS hHomProperty hDiscrAux)
    ratio_bezout_encoding_valid equationSizeBound_spec witt_norm_product
    witt_lift_relation_bound frobenius_relation_holds
    atlas_eval_ne_zero_of_prime_bound witt_lift_satisfies_cone coneHeight_bound_valid
    cone_height_bound cone_height_bound_holds

theorem thetaBound_valid {B G G₁ G₂ G' M₀ : ℕ → ℕ} (hB : ArithmeticCore.uniformIntegerVanishing B)
    (hS : ArithmeticCore.Specialization12.BoundedSaturationMembership G) (hHomProperty : ArithmeticCore.Specialization12.RationalToIntegralSolution G₂)
    (hDiscrAux : ArithmeticCore.FrobeniusProjectiveFiltration.Vojta.sharpWitnessExists G₁) (hθ : existsBoundedThetaCone G' M₀) :
    rationalFunctionHeightBoundWith M₀ (abelianHeightConstant G' exponentialBound2
      (effectiveBound B G G₁ G₂)) :=
  computable_bounds_of_cone _ _ _ _ hθ (effectiveBound_valid hB hS hHomProperty hDiscrAux)
    weighted_cone_explicit_degree_bound relative_log_height_projective

theorem finalBound_valid {B G G₁ G₂ G' M₀ M₂ : ℕ → ℕ} {M₁ : ℕ → ℕ → ℕ}
    {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hB : ArithmeticCore.uniformIntegerVanishing B) (hS : ArithmeticCore.Specialization12.BoundedSaturationMembership G)
    (hHomProperty : ArithmeticCore.Specialization12.RationalToIntegralSolution G₂) (hDiscrAux : ArithmeticCore.FrobeniusProjectiveFiltration.Vojta.sharpWitnessExists G₁)
    (hθ : existsBoundedThetaCone G' M₀) (h₁ : diagonalLogSumBoundWith M₁ C₁) (h₂ : FrameRealizabilityWithLevelBound M₂)
    (hd : diagonalThetaFactorization) :
    thetaHeightBoundWith (genusAdjustedLevel M₁ M₂ M₀)
      (genusAdjustedConstant C₁ (abelianHeightConstant G' exponentialBound2
        (effectiveBound B G G₁ G₂))) :=
  height_bound_of_cone_estimates h₁ h₂ (thetaBound_valid hB hS hHomProperty hDiscrAux hθ) hd

theorem computable_bound_composition {G F : ℕ → ℕ} {C : ℕ → ℕ → ℕ → ℕ} (hG : Computable G)
    (hF : Computable F) (hC : Computable fun x : ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2) :
    Computable fun x : ℕ × ℕ × ℕ × ℕ => abelianHeightConstant G F C x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold abelianHeightConstant
  have add := Primrec.nat_add.to_comp
  have mul := Primrec.nat_mul.to_comp
  have hg : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hn : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
  have hM : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hd : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hGComputable : Computable fun x : ℕ × ℕ × ℕ × ℕ => G (x.1 + x.2.2.1) := hG.comp (add.comp hg hM)
  have hN : Computable fun x : ℕ × ℕ × ℕ × ℕ =>
      G (x.1 + x.2.2.1) + x.1 + x.1 * G (x.1 + x.2.2.1) + 1 :=
    add.comp (add.comp (add.comp hGComputable hg) (mul.comp hg hGComputable)) (Computable.const 1)
  have hD : Computable fun x : ℕ × ℕ × ℕ × ℕ => F (G (x.1 + x.2.2.1)) * x.2.2.2 :=
    mul.comp (hF.comp hGComputable) hd
  have hCComputable : Computable fun x : ℕ × ℕ × ℕ × ℕ =>
      C (G (x.1 + x.2.2.1) + x.1 + x.1 * G (x.1 + x.2.2.1) + 1)
        (F (G (x.1 + x.2.2.1)) * x.2.2.2) x.2.1 :=
    hC.comp (Computable.pair hN (Computable.pair hD hn))
  exact mul.comp hd hCComputable

theorem exists_computable_effective_bound (B : ℕ → ℕ) (hB : Computable B) (hC : ArithmeticCore.uniformIntegerVanishing B)
    {G' M₀ : ℕ → ℕ} (hGPrimeCoeff : Computable G') (hCTwoComputable : Computable M₀) (hθ : existsBoundedThetaCone G' M₀)
    {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ : ℕ → ℕ} (hMOneComputable : Computable₂ M₁)
    (hCOneComputable : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (hMTwoComputable : Computable M₂) (h₁ : diagonalLogSumBoundWith M₁ C₁) (h₂ : FrameRealizabilityWithLevelBound M₂)
    (hd : diagonalThetaFactorization) : computableThetaHeightBound := by
  obtain ⟨C, hCProp, hS⟩ := computable_reduction_chain B hB hC
  obtain ⟨F, cF, hF⟩ := exists_computable_cone_degree_bound
  have h₈ := computable_bounds_of_cone G' M₀ F C hθ hS hF relative_log_height_projective
  exact computable_theta_height_bound hMOneComputable hCOneComputable hMTwoComputable hCTwoComputable (computable_bound_composition hGPrimeCoeff cF hCProp) h₁ h₂ h₈ hd

end ArithmeticCore.AbelianHeights2
