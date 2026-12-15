/- Reading edition
Defines scaled theta charts at a place, statements giving them away from finitely many
places and at each place, and a principle combining these into all places.
-/

module
public import P.AbelianHeights.H.HeightProofStatementsAndReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2.thetaFormIdealBound
open NumberField IsDedekindDomain Module
open scoped Nat

def hasScaledThetaChart {g M : ℕ} {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (δ : ℕ) {L' : Type} [Field L']
    [NumberField L'] (K' : Type) [Field K'] [Algebra L' K'] [Algebra (thetaFunctionField hM ρ) K']
    (w' : HeightOneSpectrum (𝓞 L')) : Prop :=
  ∃ (a : Fin (g + 1) → ThetaCharacteristic g M → L') (u₀ : Fin g → L') (r : ℕ)
    (O : Subalgebra (𝓞 L') K'),
    r ^ g ∣ δ ! ^ (6 * g) ∧ (∀ j c, w'.valuation L' (a j c) ≤ 1) ∧
    linearThetaCombination hM ρ (a 0) ≠ (0 : K') ∧
    (∀ c, algebraMap (thetaFunctionField hM ρ) K' (thetaRatio2 hM ρ c) /
      linearThetaCombination hM ρ (a 0) ∈ O) ∧
    IsSmoothFrameAbove w' O fun i => (linearThetaCombination hM ρ (a i.succ) / linearThetaCombination hM ρ (a 0) -
      algebraMap L' K' (u₀ i)) / r

def SmoothMultiplierValuationBound : Prop := formInScalarMultiple →
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (y : ThetaCharacteristic g M → L)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F)
    (m m₀ : ImportedTopFormModel L (thetaFunctionField hM ρ) g) (a : L) (N₁ δ : ℕ),
    y ≠ 0 → refFormScaledIntegral hM ρ y m₀ N₁ →
    m.tripleForm = algebraMap L (thetaFunctionField hM ρ) a • m₀.tripleForm →
    (∀ x : thetaFunctionField hM ρ, IsAlgebraic L x → x ∈ Set.range (algebraMap L _)) →
    ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K']
      [Algebra (thetaFunctionField hM ρ) K'] (j : L →+* L'),
      IsCompositum2 j (algebraMap L (thetaFunctionField hM ρ)) (algebraMap L' K')
        (algebraMap (thetaFunctionField hM ρ) K') →
      ∀ w' : HeightOneSpectrum (𝓞 L'), hasScaledThetaChart hM ρ δ K' w' →
      ∀ c ∈ smoothMultipliers2 L' (𝓞 L') (m.formIn2 L' K'), ∃ b,
        w'.valuation L' (c * j (a * (N₁ * δ ! ^ (6 * g) : ℕ))) ≤ w'.valuation L' (j (y b)) ^ 2

def scaledChartsAwayFromFinite : Prop := gaussValuationExists → projectiveCoordNormalization → chartOfGaussValuation →
  chartBaseChangeStable → ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (δ : ℕ),
    ρ (.X (zeroCharacteristic hM)) ≠ 0 → boundedDegreeRatios hM ρ δ →
    (∀ x : thetaFunctionField hM ρ, IsAlgebraic L x → x ∈ Set.range (algebraMap L _)) →
    (∃ x : Fin g → thetaFunctionField hM ρ, IsTranscendenceBasis L x) →
    ∃ S : Finset (HeightOneSpectrum (𝓞 L)),
      Eventually2 L (thetaFunctionField hM ρ) fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
        (algebraMap L' K').comp j =
          (algebraMap (thetaFunctionField hM ρ) K').comp (algebraMap L (thetaFunctionField hM ρ)) →
        ∀ w' : HeightOneSpectrum (𝓞 L'), (∀ w ∈ S, ¬@IsAbovePlace2 L L' _ _ _ _ j.toAlgebra w w') →
          hasScaledThetaChart hM ρ δ K' w'

def scaledChartsAtEachPlace : Prop := projectiveCoordNormalization → chartBaseChangeStable → EventualSmoothFrameOfDegreeLtPrime → scaledChartAllDegrees → ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (δ : ℕ),
    ρ (.X (zeroCharacteristic hM)) ≠ 0 → boundedDegreeRatios hM ρ δ →
    (∀ x : thetaFunctionField hM ρ, IsAlgebraic L x → x ∈ Set.range (algebraMap L _)) →
    (∃ x : Fin g → thetaFunctionField hM ρ, IsTranscendenceBasis L x) →
    ∀ w : HeightOneSpectrum (𝓞 L),
      Eventually2 L (thetaFunctionField hM ρ) fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
        (algebraMap L' K').comp j =
          (algebraMap (thetaFunctionField hM ρ) K').comp (algebraMap L (thetaFunctionField hM ρ)) →
        ∀ w' : HeightOneSpectrum (𝓞 L'), @IsAbovePlace2 L L' _ _ _ _ j.toAlgebra w w' →
          hasScaledThetaChart hM ρ δ K' w'

def eventuallyCombineExceptions : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (P : ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'],
    (L →+* L') → HeightOneSpectrum (𝓞 L') → Prop) (S : Finset (HeightOneSpectrum (𝓞 L))),
  Eventually2 L K (fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) →
    ∀ w' : HeightOneSpectrum (𝓞 L'), (∀ w ∈ S, ¬@IsAbovePlace2 L L' _ _ _ _ j.toAlgebra w w') →
      P L' K' j w') →
  (∀ w ∈ S, Eventually2 L K fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) →
    ∀ w' : HeightOneSpectrum (𝓞 L'), @IsAbovePlace2 L L' _ _ _ _ j.toAlgebra w w' → P L' K' j w') →
  Eventually2 L K fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) →
    ∀ w' : HeightOneSpectrum (𝓞 L'), P L' K' j w'

end ArithmeticCore.AbelianHeights2.Neron2.thetaFormIdealBound
