/- Reading edition
Combines rigidity, nonvanishing, transformation, Siegel reduction and integrality inputs
to build a quartic normalization at an explicit level, then feeds it into the theta model
to obtain abelian height upper bounds.
-/

module
public import P.AbelianHeights.T.ThetaTorsionSymplecticRigidityPart2
public import P.AbelianHeights.F.FixedLevelScaledJacobianEqualityPart2
public import P.AbelianHeights.T.ThetaTranslationLevelLiftPart2
public import P.AbelianHeights.E.ExplicitThetaCongruenceLevelPart2
public import P.AbelianHeights.T.ThetaTorsionPointRigidityPart2
public import P.AbelianHeights.J.JacobianNonvanishingFromSiegelPart2
public import P.AbelianHeights.T.ThetaClosureFromDecayProofPart2
public import P.AbelianHeights.T.ThetaPairImageLocalCriterionPart2
public import P.AbelianHeights.G.GaloisTwistedThetaPointImagePart2
public import P.AbelianHeights.Z.ZeroLocusLevelRepresentationPart2
public import P.AbelianHeights.C.CombinedLevelDivisibilityPart2
public import P.AbelianHeights.R.RationalJacobianFromDescent
public import P.AbelianHeights.T.ThetaJacobianGaloisDescent
public import P.AbelianHeights.T.ThetaImagePointMembership
public import P.AbelianHeights.T.ThetaImmersionFromFrames
public import P.AbelianHeights.L.LocalCoverFromPeriodPerturbation
public import P.AbelianHeights.A.ApproximationFromCompactLift
public import P.AbelianHeights.T.ThetaHeightCompactPreimagePart2
public import P.AbelianHeights.F.FixedLevelThetaJacobianDescent
public import P.AbelianHeights.N.NormalizedThetaJacobianDescent
public import P.AbelianHeights.W.WeightedIntegralRelationClearing
public import P.AbelianHeights.Q.QuarticNormalizationAssemblyPart2
public import P.AbelianHeights.T.ThetaModelHeightBoundAssembly

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.FaltingsHeightBounds

open ArithmeticCore.AbelianHeights2

theorem has_quartic_normalization_of_inputs
    (hBD : bigradedThetaDimensionBound) (hBoundInput : thetaLevelTwoEquivTranslate) (hNAux8 : ProjectiveEqualityIsAffine)
    (auxInput7 : EvenLevelThetaNonvanishing) (hJump2 : EvenLevelThetaFirstJetIndependence)
    {k : ℕ → ℕ} (hk : HomogeneousDegreeSeparates k) {m : ℕ → ℕ → ℕ → ℕ}
    (hm : TorsionVanishingLevel m) {frameLevel2 : ℕ → ℕ}
    (hFrameLevel : ∀ g, 0 < frameLevel2 g ∧ ∀ M : ℕ, 0 < M → frameLevel2 g ∣ M → FrameNonvanishing g M)
    {c : ℕ → ℝ} (hc : SiegelReductionConstant c) {B B' : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → JacobianNonvanishingOnSiegel g (c g) M)
    (hB' : ∀ g M : ℕ, B' g ≤ M → ThetaNullDecayAt g (c g) M) {thetaLevel2 : ℕ → ℕ}
    (hHeightPos3 : ∀ g, 0 < thetaLevel2 g ∧ ContinuousThetaTransformAtLevel g 2 (thetaLevel2 g)) {setFamily : ℕ → ℕ}
    (hKs : ∀ g, 0 < setFamily g ∧ TransformDeterminantNormalized g (setFamily g)) {Lower : ℕ → ℕ}
    (hDivisorSpec : ∀ g, 0 < Lower g ∧ ∀ M : ℕ, 0 < M → Lower g ∣ M → ComplexThetaIdealInBaseChange g M)
    {jacobianLevel : ℕ → ℕ} {D : ℕ → ℕ → ℕ} (hJacobianLevel : JacobianIntegralityLevel jacobianLevel D) :
    HasQuarticRefNormalization (quarticNormalizationLevel k m frameLevel2 B B' thetaLevel2 setFamily Lower jacobianLevel) D :=
  has_quartic_normalization_of_steps first_stage_symplectic_rigidity
    scaled_jacobian_eq_of_level_dvd theta_level_property_lift
    theta_congruence_level_two_mul theta_torsion_rigidity
    jacobian_nonvanishing_from_siegel theta_closure_from_decay theta_pair_local_criterion
    galois_twisted_point_mem_image zero_locus_level_representation uniform_statement_at_combined_level
    rational_jacobian_from_descent theta_jacobian_galois_descent theta_point_image_membership
    theta_immersion_from_frame_inputs local_cover_from_approx
    approx_from_compact_lift compact_preimage_from_decay
    fixed_level_theta_jacobian_descent descended_theta_jacobian_of_smooth
    integral_relation_holds
    hBD hBoundInput hNAux8 auxInput7 hJump2 hk hm hFrameLevel hc hB hB' hHeightPos3 hKs hDivisorSpec hJacobianLevel

theorem height_upper_bound_of_theta_inputs {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hθ : thetaHeightBoundWith M₁ C₁)
    (hBD : bigradedThetaDimensionBound) (hBoundInput : thetaLevelTwoEquivTranslate) (hNAux8 : ProjectiveEqualityIsAffine)
    (auxInput7 : EvenLevelThetaNonvanishing) (hJump2 : EvenLevelThetaFirstJetIndependence)
    {k : ℕ → ℕ} (hk : HomogeneousDegreeSeparates k) {m : ℕ → ℕ → ℕ → ℕ}
    (hm : TorsionVanishingLevel m) {frameLevel2 : ℕ → ℕ}
    (hFrameLevel : ∀ g, 0 < frameLevel2 g ∧ ∀ M : ℕ, 0 < M → frameLevel2 g ∣ M → FrameNonvanishing g M)
    {c : ℕ → ℝ} (hc : SiegelReductionConstant c) {B B' : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → JacobianNonvanishingOnSiegel g (c g) M)
    (hB' : ∀ g M : ℕ, B' g ≤ M → ThetaNullDecayAt g (c g) M) {thetaLevel2 : ℕ → ℕ}
    (hHeightPos3 : ∀ g, 0 < thetaLevel2 g ∧ ContinuousThetaTransformAtLevel g 2 (thetaLevel2 g)) {setFamily : ℕ → ℕ}
    (hKs : ∀ g, 0 < setFamily g ∧ TransformDeterminantNormalized g (setFamily g)) {Lower : ℕ → ℕ}
    (hDivisorSpec : ∀ g, 0 < Lower g ∧ ∀ M : ℕ, 0 < M → Lower g ∣ M → ComplexThetaIdealInBaseChange g M)
    {jacobianLevel : ℕ → ℕ} {levelExponent : ℕ → ℕ → ℕ} (hJacobianLevel : JacobianIntegralityLevel jacobianLevel levelExponent)
    {L₂ R : ℕ → ℕ} {δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} (hT : ThetaNondegeneracyLevel L₂ δ b)
    (hR : ∀ g, 0 < R g) (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → constantFunctionsRational g M hM)
    {sectionDefect : ℕ → ℕ → ℕ → ℕ} (hD : TorsionFieldConstruction sectionDefect) (hb : ThetaRatioFunctionExpansion)
    (hgen : FunctionsAreThetaRatios) (hBase61 : uniformizationHitsOpens) :
    HeightUpperBound2 (heightBoundConstant
      (fun g n => M₁ g n * ((quarticNormalizationLevel k m frameLevel2 B B' thetaLevel2 setFamily Lower jacobianLevel g * L₂ g * R g) *
        (quarticNormalizationLevel k m frameLevel2 B B' thetaLevel2 setFamily Lower jacobianLevel g * L₂ g * R g)))
      (fun g n M d => C₁ g n M d + ⌈thetaHeightConstant levelExponent δ b g M d⌉₊) sectionDefect discriminantErrorTerm) :=
  height_upper_bound_of_parts hθ
    (has_quartic_normalization_of_inputs hBD hBoundInput hNAux8 auxInput7 hJump2 hk hm hFrameLevel hc hB hB' hHeightPos3 hKs hDivisorSpec
      hJacobianLevel)
    hT hR hC hD hb hgen hBase61

end ArithmeticCore.AbelianHeights2.FaltingsHeightBounds
