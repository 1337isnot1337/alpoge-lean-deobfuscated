/- Reading edition
Defines hypotheses linking Galois-stable pairs of torsion lines, theta averages over split
Cartan normalizers, local valuation restrictions and archimedean estimates to a bound on
the height of j.
-/

module
public import P.Consequences.E.ExceptionalPrimesAndSpecialJEstimates

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

def IsSplitTraceless {p : ℕ} (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  J.trace = 0 ∧ J.det ≠ 0 ∧ ∃ a : ZMod p, a ^ 2 + J.det = 0

noncomputable def positivePrime (p : ℕ) [Fact p.Prime] : {x : ℝ // 0 < x} :=
  ⟨p, Nat.cast_pos.mpr (Fact.out : p.Prime).pos⟩

noncomputable def positivePrimeInv (p : ℕ) [Fact p.Prime] : {x : ℝ // 0 < x} :=
  ⟨(p : ℝ)⁻¹, inv_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)⟩

noncomputable def discriminantRatio2 {p : ℕ} [Fact p.Prime] (τ : ℍ) (a : Fin 2 → ZMod p) : ℂ :=
  if a 0 = 0 then
    ModularForm.discriminant τ / ((p : ℂ) ^ 12 * ModularForm.discriminant (positivePrime p • τ))
  else
    ModularForm.discriminant τ /
      ModularForm.discriminant (positivePrimeInv p • ((((a 1 / a 0).val : ℕ) : ℝ) +ᵥ τ))

def IsGaloisStableTorsionLinePair {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : Fin 2 → GeometricPoints W) : Prop :=
  (∀ i, addOrderOf (T i) = p) ∧ T 1 ∉ AddSubgroup.zmultiples (T 0) ∧
    ∀ σ i, ∃ j, galoisAction W σ (T i) ∈ AddSubgroup.zmultiples (T j)

def IsTorsionProductSumAndProduct {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : Fin 2 → GeometricPoints W) (x y : F) : Prop :=
  algebraMap F (AlgebraicClosure F) x = normalizedTorsionProduct _ p (T 0) + normalizedTorsionProduct _ p (T 1) ∧
    algebraMap F (AlgebraicClosure F) y = normalizedTorsionProduct _ p (T 0) * normalizedTorsionProduct _ p (T 1)

def TorsionProductSymmetricDescent : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : Fin 2 → GeometricPoints W), W.Δ ≠ 0 → p.Prime → 5 ≤ p → IsGaloisStableTorsionLinePair W p T →
      ∃ x y : F, IsTorsionProductSumAndProduct W p T x y

def ThetaTorsionGaloisCompatibility : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ), W.Δ ≠ 0 → 20 ≤ p → admissibleParams p n s k →
    IsTernaryThetaKernel n κ → IsWeilRepresentation ρ → IsScaledEisensteinPair (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ →
      ∃ (e : (Fin 2 → ZMod p) →+ GeometricPoints W) (f : (Fin 3 → ZMod p) → AlgebraicClosure F)
        (ζ : AlgebraicClosure F), IsTorsionBasis W p e ∧ (∀ x, ι (f x) = μ ^ k * etaTwist κ s τ x) ∧
        ι ζ = ZMod.stdAddChar (1 : ZMod p) ∧ (∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)),
          σ ζ = ζ ^ t.val ∧ (∀ a, galoisAction W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1)) ∧
          ∀ x, ι (σ (f x)) = tensorAction ρ g (fun y => ι (f y)) x) ∧
        ∀ a, a ≠ 0 → ι (normalizedTorsionProduct _ p (e a)) = discriminantRatio2 τ a

def ThetaTorsionCompatibilityOfModularData : Prop :=
  ModularValueGaloisCompatibility → EisensteinFormsWithGaloisAction → ThetaEtaTransformationAndExpansion → ComplexUniformization3 → GeometricTorsionProductIdentity → LatticeDiscriminantProduct →
    ThetaTorsionGaloisCompatibility

def CyclotomicOrSplitThetaVanishing : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (T : Fin 2 → GeometricPoints W), W.Δ ≠ 0 → hugePrimeThreshold ≤ p → admissibleParams p n s k →
    IsTernaryThetaKernel n κ → IsWeilRepresentation ρ → IsGaloisStableTorsionLinePair W p T →
      HasCyclotomicAuxiliaryValue W p k ∨ ∀ (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ),
        IsScaledEisensteinPair (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ →
        ∃ (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : Fin 2 → ZMod p) (c : ZMod p),
          c ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ᵥ* J = c • a ∧ b ᵥ* J = -c • b ∧
          ι (normalizedTorsionProduct _ p (T 0)) = discriminantRatio2 τ a ∧ ι (normalizedTorsionProduct _ p (T 1)) = discriminantRatio2 τ b ∧
          averageOverNormalizer ρ J (thetaComponent κ τ) = 0

def SplitThetaDichotomyOfModularBounds : Prop :=
  ThetaEtaTransformationAndExpansion → NonarchimedeanModularValueBound → ModularValueGaloisCompatibility → BoundedFundamentalDomainModulus → ThetaTorsionGaloisCompatibility → CyclotomicOrSplitThetaVanishing

def SplitNormalizerCharacterNonvanishing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ψ : AddChar (ZMod p) K)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (s : Finset SL(2, ZMod p)) (V Z : Finset (Fin 3 → ZMod p))
    (ν : ZMod p) (c : SL(2, ZMod p) → (Fin 3 → ZMod p) → K), ψ ≠ 1 → hugePrimeThreshold ≤ p →
    IsSplitTraceless J → J 1 0 ≠ 0 → s ⊆ cartanNormalizer J → s.Nonempty →
    (∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s) → V.Nonempty → V.card ≤ 36 → ν ≠ 0 → (∀ v ∈ V, v ⬝ᵥ v = ν) →
    Z.card ≤ 200 → (∀ g ∈ s, ∀ v ∈ V, c g v ≠ 0) → ∃ x ∉ Z,
      ∑ g ∈ s, ∑ v ∈ V, c g v * ψ ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ v)) / g 1 0) ≠ 0

def SplitNonvanishingOfIndependence : Prop := SparseQuadraticCharacterIndependence → SplitNormalizerCharacterNonvanishing

def SplitThetaNonvanishingAwayFromP : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : Fin 2 → ZMod p) (c : ZMod p) (F : Type) [Field F]
    [NumberField F] (W : WeierstrassCurve F) (φ : F →+* ℂ) (τ : ℍ) (μ : ℂ) (x y : F)
    (w : HeightOneSpectrum (𝓞 F)), hugePrimeThreshold ≤ p → admissibleParams p n s k → IsTernaryThetaKernel n κ →
    IsWeilRepresentation ρ → W.Δ ≠ 0 → c ≠ 0 → a ≠ 0 → b ≠ 0 → a ᵥ* J = c • a → b ᵥ* J = -c • b →
    IsScaledEisensteinPair (φ W.c₄) (φ W.c₆) τ μ → φ x = discriminantRatio2 τ a + discriminantRatio2 τ b →
    φ y = discriminantRatio2 τ a * discriminantRatio2 τ b → 1 < w.valuation F (jInv2 W) → w.valuation F (p : F) = 1 →
    w.valuation F x < 1 → w.valuation F y < 1 → averageOverNormalizer ρ J (thetaComponent κ τ) ≠ 0

def SplitThetaNonvanishingOfLocalData : Prop :=
  SplitNormalizerCharacterNonvanishing → ThetaEtaTransformationAndExpansion → NonarchimedeanModularValueBound → ComplexUniformization3 → LatticeDiscriminantProduct → LocalTorsionProductDichotomy →
    SplitThetaNonvanishingAwayFromP

def TorsionProductObstructionAboveP : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (T : Fin 2 → GeometricPoints W)
    (x y : F) (w : HeightOneSpectrum (𝓞 F)), W.Δ ≠ 0 → p.Prime → 20 ≤ p → 2 * finrank ℚ F + 1 < p →
    IsGaloisStableTorsionLinePair W p T → IsTorsionProductSumAndProduct W p T x y → 1 < w.valuation F (jInv2 W) →
    w.valuation F (p : F) < 1 → -((p : ℤ) ^ 2 - 1) * projectiveVanishingOrder w (jInv2 W) ≤ 12 * projectiveVanishingOrder w (p : F) ∨
      ¬ (w.valuation F x < 1 ∧ w.valuation F y < 1)

def SignedQuadraticBoxPairBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p)) (A B : ℕ) (s : ℤˣ),
    (∀ v, (∀ u, QuadraticMap.polar Q v u = 0) → v = 0) → Q ![0, 1] ≠ 0 → 1 ≤ A → A ≤ B →
    4 * B < p →
      (((((Finset.Icc (-A : ℤ) A ×ˢ Finset.Icc (-B : ℤ) B) ×ˢ (Finset.Icc (-A : ℤ) A ×ˢ
        Finset.Icc (-B : ℤ) B)).filter fun z => Q ![z.1.1, z.1.2] = (s : ℤ) * Q ![z.2.1, z.2.2]).card : ℕ) : ℝ)
        ≤ 10 ^ 5 * (1 + A * B / p) * (A * B) * (1 + log A) ^ 2

def SplitThetaNonvanishingAtCusp : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : Fin 2 → ZMod p) (c : ZMod p) (τ : ℍ),
    hugePrimeThreshold ≤ p → n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 → IsTernaryThetaKernel n κ → IsWeilRepresentation ρ →
    ρ (-1) * ρ (-1) = 1 → tensorAction ρ (-1) (thetaComponent κ τ) = thetaComponent κ τ → c ≠ 0 → a ≠ 0 →
    b ≠ 0 → a ᵥ* J = c • a → b ᵥ* J = -c • b → a 0 ≠ 0 → b 0 ≠ 0 → τ ∈ ModularGroup.fd →
    log p ^ 20 ≤ τ.im → averageOverNormalizer ρ J (thetaComponent κ τ) ≠ 0

def SplitCuspNonvanishingOfEstimates : Prop :=
  SignedQuadraticBoxPairBound → MatrixCoefficientAmbiguityBound → UnaryThetaConcentrationBounds → SplitThetaNonvanishingAtCusp

def VerticalDiscriminantRatioLowerBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ) (c₄ c₆ μ : ℂ), 5 ≤ p → τ ∈ ModularGroup.fd → IsScaledEisensteinPair c₄ c₆ τ μ →
    c₄ ^ 3 ≠ c₆ ^ 2 → ((p : ℝ) - 1) * (log (max 1 ‖1728 * c₄ ^ 3 / (c₄ ^ 3 - c₆ ^ 2)‖) - 10) ≤
      log ‖discriminantRatio2 τ (![0, 1] : Fin 2 → ZMod p)‖ + 20 * log p

def DiscriminantRatioLowerBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ) (c₄ c₆ μ : ℂ) (a : Fin 2 → ZMod p), 5 ≤ p →
    τ ∈ ModularGroup.fd → IsScaledEisensteinPair c₄ c₆ τ μ → c₄ ^ 3 ≠ c₆ ^ 2 → a ≠ 0 →
      -log (max 1 ‖1728 * c₄ ^ 3 / (c₄ ^ 3 - c₆ ^ 2)‖) - 24 * log p - 1000 ≤ log ‖discriminantRatio2 τ a‖

def TorsionJHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (T : Fin 2 → GeometricPoints W)
    (x y : F), W.Δ ≠ 0 → p.Prime → hugePrimeThreshold ≤ p → IsGaloisStableTorsionLinePair W p T →
    IsTorsionProductSumAndProduct W p T x y →
    (∀ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F (jInv2 W) → w.valuation F (p : F) = 1 →
      ¬ (w.valuation F x < 1 ∧ w.valuation F y < 1)) →
    (∀ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F (jInv2 W) → w.valuation F (p : F) < 1 →
      -((p : ℤ) ^ 2 - 1) * projectiveVanishingOrder w (jInv2 W) ≤ 12 * projectiveVanishingOrder w (p : F) ∨
        ¬ (w.valuation F x < 1 ∧ w.valuation F y < 1)) →
    (∀ (φ : F →+* ℂ) (r : ℂ), r ^ 2 - φ x * r + φ y = 0 →
      -log (max 1 ‖φ (jInv2 W)‖) - 24 * log p - 1000 ≤ log ‖r‖) →
    (∀ φ : F →+* ℂ, log (max 1 ‖φ (jInv2 W)‖) ≤ 8 * log p ^ 20 ∨ ∃ r : ℂ, r ^ 2 - φ x * r + φ y = 0 ∧
      ((p : ℝ) - 1) * (log (max 1 ‖φ (jInv2 W)‖) - 10) ≤ log ‖r‖ + 20 * log p) →
      ht (jInv2 W) ≤ log p ^ 21

def RootHeightBoundOfValuationBounds : Prop := TorsionProductValuationBounds → TorsionJHeightBound

def SplitCartanConclusionOfThetaBounds : Prop :=
  ThetaWeightExists → FiniteWeilRepresentation → ThetaEtaTransformationAndExpansion → BoundedFundamentalDomainModulus → TorsionProductSymmetricDescent → CyclotomicOrSplitThetaVanishing →
    SplitThetaNonvanishingAwayFromP → TorsionProductObstructionAboveP → SplitThetaNonvanishingAtCusp → VerticalDiscriminantRatioLowerBound →
    DiscriminantRatioLowerBound → TorsionJHeightBound → StableLinePairHeightOrAuxiliary

end ArithmeticResults
