/- Reading edition
Formulates modular transformation, Galois compatibility and theta nonvanishing estimates,
then specifies how cyclotomic and local bounds yield a height or radical inequality for
elliptic curves.
-/

module
public import P.Consequences.C.CartanImageHeightBoundStatements

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

def ThetaWeightExists : Prop := ∀ n : ℕ, n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 → ∃ κ, IsTernaryThetaKernel n κ

def FiniteWeilRepresentation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∃ ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ, IsWeilRepresentation ρ

def ThetaEtaTransformationAndExpansion : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ),
    20 ≤ p → admissibleParams p n s k → IsTernaryThetaKernel n κ → IsWeilRepresentation ρ →
      (∀ (γ : SL(2, ℤ)) (τ : ℍ) (x : Fin 3 → ZMod p), ((fun τ => etaTwist κ s τ x) ∣[(k : ℤ)] γ) τ =
        tensorAction ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (etaTwist κ s τ) x) ∧
      ∀ x : Fin 3 → ZMod p, ∃ (a b : ℕ → ℤ), (∀ τ : ℍ,
        HasSum (fun m => (a m : ℂ) * Function.Periodic.qParam p τ ^ m) (etaTwist κ s τ x) ∧
        HasSum (fun m => (b m : ℂ) * Function.Periodic.qParam p τ ^ m)
          (thetaComponent κ τ x / Function.Periodic.qParam (24 * p) τ ^ n)) ∧
        b 0 = ∑ᶠ (v : Fin 3 → ℤ) (_ : v ⬝ᵥ v = 2 * n ∧ (fun i => (v i : ZMod p)) = x), κ v

def LevelOneDiscriminantExpansion : Prop :=
  ∀ (A : Subring ℂ) (m a : ℕ) (g : ModularForm 𝒮ℒ (12 * m : ℕ)), (∀ i, (qExpansion 1 g).coeff i ∈ A) →
    (∀ i < a, (qExpansion 1 g).coeff i = 0) → ∃ c : ℕ → ℂ, (∀ i, c i ∈ A) ∧ (∀ i < a, c i = 0) ∧
      c a = (qExpansion 1 g).coeff a ∧ (∀ i, m < i → c i = 0) ∧ ∀ τ, g τ =
        ∑ i ∈ Finset.range (m + 1), c i * ModularForm.discriminant τ ^ i * ModularForm.E₄ τ ^ (3 * (m - i))

def NonarchimedeanModularValueBound : Prop :=
  ∀ (N m : ℕ) (g : ModularForm (Gamma N) (12 * m : ℕ)) (L : Subfield ℂ) (v : AbsoluteValue L ℝ) (τ : ℍ)
    (μ : ℂ) (c D : L), 1 ≤ N → IsNonarchimedean v → μ ≠ 0 → (c : ℂ) = μ ^ 12 * ModularForm.E₄ τ ^ 3 →
    (D : ℂ) = μ ^ 12 * ModularForm.discriminant τ →
    (∀ (γ : SL(2, ℤ)) (i : ℕ), ∃ a : L,
      (qExpansion N ((g : ℍ → ℂ) ∣[((12 * m : ℕ) : ℤ)] γ)).coeff i = a ∧ v a ≤ 1) →
      (∀ y : L, (y : ℂ) = μ ^ (12 * m) * g τ → v y ≤ max (v c) (v D) ^ m) ∧
      (v D < v c → (∀ γ : SL(2, ℤ), ∃ (r : ℕ) (a : L), v a = 1 ∧
        (qExpansion N ((g : ℍ → ℂ) ∣[((12 * m : ℕ) : ℤ)] γ)).coeff r = a ∧
        ∀ i < r, (qExpansion N ((g : ℍ → ℂ) ∣[((12 * m : ℕ) : ℤ)] γ)).coeff i = 0) → g τ ≠ 0)

def ModularValueBoundOfExpansion : Prop := LevelOneDiscriminantExpansion → NonarchimedeanModularValueBound

def ModularValueGaloisCompatibility : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)) (σ : ℂ ≃+* ℂ)
    (u : Equiv.Perm ι), 1 ≤ N → (∀ i, k (u i) = k i) →
    (∀ i (γ : SL(2, ℤ)), (g i : ℍ → ℂ) ∣[(k i : ℤ)] γ ∈
      Submodule.span ℂ {f : ℍ → ℂ | ∃ j, k j = k i ∧ f = g j}) →
    (∀ i m, σ ((qExpansion N (g i)).coeff m) = (qExpansion N (g (u i))).coeff m) →
    ∀ (c₄ c₆ : ℂ) (τ τ' : ℍ) (μ μ' : ℂ), IsScaledEisensteinPair c₄ c₆ τ μ → IsScaledEisensteinPair (σ c₄) (σ c₆) τ' μ' →
      ∃ γ : SL(2, ℤ), ∀ i, σ (μ ^ k i * g i τ) = μ' ^ k i * ((g (u i) : ℍ → ℂ) ∣[(k i : ℤ)] γ) τ'

def EisensteinFormsWithGaloisAction : Prop :=
  ∀ (p k : ℕ) [Fact p.Prime], 3 ≤ k → ∃ g : (Fin 2 → ZMod p) → ModularForm (Gamma p) k,
    (∀ a τ, (2 * π * Complex.I) ^ k * g a τ = ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0) ∧
    ∀ (σ : ℂ ≃+* ℂ) (t : ZMod p), σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t → ∀ a m,
      σ ((qExpansion p (g a)).coeff m) = (qExpansion p (g ![a 0, t * a 1])).coeff m

def BoundedFundamentalDomainModulus : Prop :=
  ∀ c₄ c₆ : ℂ, c₄ ^ 3 ≠ c₆ ^ 2 → ∃ τ μ, τ ∈ ModularGroup.fd ∧ IsScaledEisensteinPair c₄ c₆ τ μ ∧
    ‖μ‖ ^ 12 ≤ 10 ^ 10 * max (‖c₄‖ ^ 3) (‖c₆‖ ^ 2) ∧
    log (max 1 ‖1728 * c₄ ^ 3 / (c₄ ^ 3 - c₆ ^ 2)‖) ≤ 7 * τ.im + 100

def ThetaTorsionGaloisRealization : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ), W.Δ ≠ 0 → 20 ≤ p → admissibleParams p n s k →
    IsTernaryThetaKernel n κ → IsWeilRepresentation ρ → IsScaledEisensteinPair (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ →
      ∃ (e : (Fin 2 → ZMod p) →+ GeometricPoints W) (f : (Fin 3 → ZMod p) → AlgebraicClosure F)
        (ζ : AlgebraicClosure F), IsTorsionBasis W p e ∧ (∀ x, ι (f x) = μ ^ k * etaTwist κ s τ x) ∧
        ι ζ = ZMod.stdAddChar (1 : ZMod p) ∧ ∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)),
          σ ζ = ζ ^ t.val ∧ (∀ a, galoisAction W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1)) ∧
          ∀ x, ι (σ (f x)) = tensorAction ρ g (fun y => ι (f y)) x

def ThetaRealizationOfModularData : Prop :=
  ModularValueGaloisCompatibility → EisensteinFormsWithGaloisAction → ThetaEtaTransformationAndExpansion → ComplexUniformization3 → GeometricTorsionProductIdentity → ThetaTorsionGaloisRealization

def SparseQuadraticCharacterIndependence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ψ : AddChar (ZMod p) K) (s : Finset (ZMod p × ZMod p))
    (c : ZMod p × ZMod p → K), ψ ≠ 1 → (s.card + 1) ^ 2 ^ s.card < p →
    (∀ t : ZMod p, ∑ z ∈ s, c z * ψ (z.1 * t ^ 2 + z.2 * t) = 0) → ∀ z ∈ s, c z = 0

def QuadraticCharacterSumNonvanishing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ψ : AddChar (ZMod p) K)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (s : Finset SL(2, ZMod p)) (V Z : Finset (Fin 3 → ZMod p))
    (ν : ZMod p) (c : SL(2, ZMod p) → (Fin 3 → ZMod p) → K), ψ ≠ 1 → hugePrimeThreshold ≤ p →
    IsAnisotropicTraceless J → s ⊆ cartanNormalizer J → s.Nonempty → (∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s) →
    V.Nonempty → V.card ≤ 36 → ν ≠ 0 → (∀ v ∈ V, v ⬝ᵥ v = ν) → Z.card ≤ 200 →
    (∀ g ∈ s, ∀ v ∈ V, c g v ≠ 0) → ∃ x ∉ Z,
      ∑ g ∈ s, ∑ v ∈ V, c g v * ψ ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ v)) / g 1 0) ≠ 0

def SumNonvanishingOfIndependence : Prop := SparseQuadraticCharacterIndependence → QuadraticCharacterSumNonvanishing

def ThetaSumNonvanishingAtJPole : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (j : F)
    (τ : ℍ) (w : HeightOneSpectrum (𝓞 F)), hugePrimeThreshold ≤ p → admissibleParams p n s k →
    IsTernaryThetaKernel n κ → IsWeilRepresentation ρ → IsAnisotropicTraceless J →
    φ j * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 → 1 < w.valuation F j →
    w.valuation F (p : F) = 1 → averageOverNormalizer ρ J (thetaComponent κ τ) ≠ 0

def JPoleNonvanishingOfModularBounds : Prop := QuadraticCharacterSumNonvanishing → ThetaEtaTransformationAndExpansion → NonarchimedeanModularValueBound → ThetaSumNonvanishingAtJPole

def JPoleOrderBoundAbovePrime : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (w : HeightOneSpectrum (𝓞 F)), W.Δ ≠ 0 → p.Prime → 20 ≤ p → 2 * finrank ℚ F + 1 < p →
    HasCartanNormalizerImage W p → w.valuation F (p : F) < 1 →
      -(p ^ 2 - 1) * projectiveVanishingOrder w (jInv2 W) ≤ 12 * projectiveVanishingOrder w (p : F)

def JPoleBoundOfTorsionData : Prop :=
  TruncatedXAdditionLaw → VariableChangePointEquivalence → GeometricTorsionProductIdentity → ThetaTorsionGaloisRealization → ThetaWeightExists → FiniteWeilRepresentation →
    BoundedFundamentalDomainModulus → JPoleOrderBoundAbovePrime

def AnisotropicQuadraticBoxCount : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p)) (A B : ℕ) (s : ℤˣ),
    Q.Anisotropic → 1 ≤ A → A ≤ B → 4 * B < p →
      (((((Finset.Icc (-A : ℤ) A ×ˢ Finset.Icc (-B : ℤ) B) ×ˢ (Finset.Icc (-A : ℤ) A ×ˢ
        Finset.Icc (-B : ℤ) B)).filter fun z => Q ![z.1.1, z.1.2] = (s : ℤ) * Q ![z.2.1, z.2.2]).card : ℕ) : ℝ)
        ≤ 10 ^ 5 * (1 + A * B / p) * (A * B) * (1 + log A) ^ 2

noncomputable def unaryThetaComponent {p : ℕ} (c : ZMod 48) (τ : ℍ) (x : ZMod p) : ℂ :=
  ∑' m : ℤ, if (m : ZMod 48) = c ∧ (m : ZMod p) = x then
    Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p)) else 0

noncomputable def ambiguityFunction {p : ℕ} [Fact p.Prime] (φ : ZMod p → ℂ) (a b : ZMod p) : ℂ :=
  ∑ x, φ (x + a) * (starRingEnd ℂ) (φ x) * scaledAddChar (-(2 * x + a) * b)

def MatrixCoefficientAmbiguityBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ), 5 ≤ p → IsWeilRepresentation ρ →
    ∀ (g : SL(2, ZMod p)) (φ φ' : ZMod p → ℂ), p * ‖star φ' ⬝ᵥ (ρ g *ᵥ φ)‖ ^ 2 ≤ ∑ v : Fin 2 → ZMod p,
      ‖ambiguityFunction φ (v 1) (v 0)‖ * ‖ambiguityFunction φ' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖

def UnaryThetaConcentrationBounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ), hugePrimeThreshold ≤ p → τ ∈ ModularGroup.fd →
    (∑ x : ZMod p, ‖unaryThetaComponent c τ x‖) ^ 2 ≤
      100 * (1 + √(p / τ.im)) * ∑ x : ZMod p, ‖unaryThetaComponent c τ x‖ ^ 2 ∧
    (τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ) → ∀ a b : ZMod p,
      ‖ambiguityFunction (unaryThetaComponent c τ) a b‖ ≤ (∑ x : ZMod p, ‖unaryThetaComponent c τ x‖ ^ 2) / (p : ℝ) ^ 9 ∨
        ∃ a' b' : ℤ, a = 48 * a' ∧ 2 * b = b' ∧ |(a' : ℝ)| ≤ log p * √(p / τ.im) ∧
          |(b' : ℝ)| ≤ 100 * log p * √(p * τ.im))

def ThetaSumNonvanishingHighInCusp : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ), hugePrimeThreshold ≤ p →
    n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 → IsTernaryThetaKernel n κ → IsWeilRepresentation ρ → ρ (-1) * ρ (-1) = 1 →
    tensorAction ρ (-1) (thetaComponent κ τ) = thetaComponent κ τ → IsAnisotropicTraceless J → τ ∈ ModularGroup.fd →
    log p ^ 20 ≤ τ.im → averageOverNormalizer ρ J (thetaComponent κ τ) ≠ 0

def CuspNonvanishingOfThetaEstimates : Prop := AnisotropicQuadraticBoxCount → MatrixCoefficientAmbiguityBound → UnaryThetaConcentrationBounds → ThetaSumNonvanishingHighInCusp

def HasCyclotomicAuxiliaryValue {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p k : ℕ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (y : L),
    IsCyclotomicExtension {p} F L ∧ y ≠ 0 ∧
    (∀ w : HeightOneSpectrum (𝓞 L), 3 * min 0 (projectiveVanishingOrder w (algebraMap F L (jInv2 W))) -
      144 * projectiveVanishingOrder w (p : L) ≤ projectiveVanishingOrder w (y ^ 24 / algebraMap F L W.Δ ^ (2 * k))) ∧
    ∀ σ : L →+* ℂ, ‖σ (y ^ 24 / algebraMap F L W.Δ ^ (2 * k))‖ ≤
      (p : ℝ) ^ 300 * max 1 ‖σ (algebraMap F L (jInv2 W))‖ ^ 3

def SmallHeightOrCyclotomicValue : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    hugePrimeThreshold ≤ p → 2 * finrank ℚ F + 1 < p → HasCartanNormalizerImage W p →
      ht (jInv2 W) ≤ log p ^ 21 ∨ HasCyclotomicAuxiliaryValue W p (if p % 3 = 2 then 2 else 10)

def CyclotomicAlternativeOfThetaData : Prop :=
  ThetaWeightExists → FiniteWeilRepresentation → ThetaEtaTransformationAndExpansion → NonarchimedeanModularValueBound → ModularValueGaloisCompatibility → BoundedFundamentalDomainModulus →
    ThetaTorsionGaloisRealization → ThetaSumNonvanishingAtJPole → JPoleOrderBoundAbovePrime → ThetaSumNonvanishingHighInCusp → SmallHeightOrCyclotomicValue

def LocalJBoundAndDiscriminantDivisibility : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 20 ≤ p →
    HasCartanNormalizerImage W p → logDenominatorRadical (jInv2 W) ≤ 1 / p * ht (jInv2 W) + log p ∧
      (p % 3 = 1 → ∀ w : HeightOneSpectrum (𝓞 F), w.valuation F (6 * p : F) = 1 →
        0 ≤ projectiveVanishingOrder w (jInv2 W) → 3 ∣ projectiveVanishingOrder w W.Δ)

def LocalBoundsOfTorsionRealization : Prop :=
  TorsionProductValuationBounds → GeometricTorsionProductIdentity → VariableChangePointEquivalence → ThetaTorsionGaloisRealization → ThetaWeightExists → FiniteWeilRepresentation →
    BoundedFundamentalDomainModulus → LocalJBoundAndDiscriminantDivisibility

def RadicalAlternativeOfLocalBounds : Prop := SmallHeightOrCyclotomicValue → LocalJBoundAndDiscriminantDivisibility → heightOrRadicalBound

def ConsequencesOfRadicalAlternative : Prop := heightOrRadicalBound → heightBoundStatement ∧ uniformPrimeBound

end ArithmeticResults
