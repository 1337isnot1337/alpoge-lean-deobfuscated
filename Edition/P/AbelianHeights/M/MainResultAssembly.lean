/- Reading edition
Combines many intermediate hypotheses on theta functions, bounds and level structures into
a uniform level statement, then assembles that with divisibility-level hypotheses into the
final conclusion.
-/

module
public import P.AbelianHeights.T.ThetaAutomorphismReductionStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

theorem level_statement_of_components (hEval44 : CyclotomicEndomorphismAndPhaseClosure)
    (hdesc : ∀ g M : ℕ, ThetaIdealCyclotomicSpan g M)
    (hAllLevels3 : ∀ (g M : ℕ) (hM : 0 < M), ThetaIdealTwistInvariance g M hM)
    (hDvdEval : IdealTwistToPointVanishing) (exists_aux_bound : VanishingToProjectiveTransformation)
    (hB : ZariskiClosureCharacteristicRecovery) (hχ : completeSystemMonomialNonzero) (hT : ScalingPreservesCompleteSystems)
    (hWitness : ThetaNonvanishing2) (hExistsLevel2 : ThetaConstantsDetermineVectorImage) (hScaled8 : TwistPhaseBasicProperties)
    (hCombine11 : ProjectiveToAutThetaTransformation) (hhom : ThetaVanishingStableUnderScaling)
    (hprime : ThetaRelationIdealPrime) (hGenerated5 : ThetaQuotientTranscendenceDegree) (hReduction47 : PrimeEqualityByDimension)
    (hMainTerm : AlgIndepUnderCoeffAutomorphism) (hSumZero9 : GenusZeroAutThetaTransformation) : AutThetaTransformationOnMultiples := by
  intro g
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨1, one_pos, fun M hM _ => hSumZero9 M hM⟩
  obtain ⟨M₁, hM₁, h₁⟩ := exists_aux_bound hB hχ hT hWitness hExistsLevel2 hScaled8 g
  refine ⟨2 * M₁, by positivity, fun M hM hdvd => ?_⟩
  have hTwoDvdM : 2 ∣ M := Dvd.dvd.trans ⟨M₁, rfl⟩ hdvd
  have h2 : 2 ≤ M := Nat.le_of_dvd hM hTwoDvdM
  exact hCombine11 hhom hprime hGenerated5 hReduction47 hMainTerm g M hM hg h2 hTwoDvdM
    (h₁ M hM (Dvd.dvd.trans ⟨2, by ring⟩ hdvd)
      (hDvdEval hEval44 g M hM (hdesc g M) (hAllLevels3 g M hM)))

theorem final_of_level_and_bounds (hFinal36 : ConjugationStepsImplyNormalizedRef)
    (hcyc : CyclotomicEmbeddingCompatibility) (hbij : CharacteristicScalingIsPerm) (hScaled8 : TwistPhaseBasicProperties)
    (hrefl : TrivialTwistRelationIdeal) (hLogNormNonneg5 : AutTransformationImpliesConjugateRealization) (hInput43 : EmbeddingExtendsToComplexAut)
    (hconj : AutThetaTransformationOnMultiples)
    (hN : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ConjugateJacobianNormalization g M hM)
    (hB : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      ∃ N₁ : ℕ, 0 < N₁ ∧ ScaledIntegralRefForm g M hM N₁) : NormalizedRefAfterQuarticExtExists := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := hconj g
  obtain ⟨M₂, hM₂, h₂⟩ := hN g
  obtain ⟨M₃, hMThreePos, h₃⟩ := hB g
  refine ⟨M₁ * M₂ * M₃, by positivity, fun M hM hdvd => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃, by ring⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * M₃, by ring⟩ hdvd
  have d₃ : M₃ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂, by ring⟩ hdvd
  obtain ⟨N₁, hN₁, hb⟩ := h₃ M hM d₃
  exact ⟨N₁, hN₁, hFinal36 hcyc hbij hScaled8 hrefl g M hM N₁ (hLogNormNonneg5 hcyc hInput43 g M hM (h₁ M hM d₁))
    (h₂ M hM d₂) hb⟩

end ArithmeticCore.AbelianHeights2
