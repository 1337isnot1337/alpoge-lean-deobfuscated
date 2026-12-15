/- Reading edition
Defines computable bound statements for number fields and cone charts, covering weight
heights, discriminants, primitive elements, Bezout identities, integrality, power basis
coefficients and theta cone realizations.
-/

module
public import P.AbelianHeights.A.AtlasCoordinatesAndStageEquations
public import P.AbelianHeights.E.EffectiveThetaConeAndFrameBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial NumberField Height Module

def WeightHeightBoundWith (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N : ℕ), 𝒞.HasComplexityAtMost N → ∀ (L L' : Type) [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L'),
    (∀ G ∈ 𝒞.I, aeval (𝒞.combineConeCoordinates t y) G = 0) →
    logHeight (fun f => aeval (𝒞.combineConeCoordinates t y) (𝒞.W f)) / finrank ℚ L' ≤
      𝒞.k₁ * logHeight t / finrank ℚ L + F N

def DiscriminantExtensionBoundWith (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N d : ℕ), 𝒞.HasComplexityAtMost N → d ≤ N → ∀ (L L' : Type) [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra L L'], finrank ℚ L' ≤ d → ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'),
      IntermediateField.adjoin L (Set.range y) = ⊤ →
      (∀ G ∈ 𝒞.I, aeval (𝒞.combineConeCoordinates t y) G = 0) →
      Real.log |(discr L' : ℝ)| ≤
        finrank L L' * Real.log |(discr L : ℝ)| + F N * (logHeight t + finrank ℚ L)

def ArchimedeanScalingExistsWith (F : ℕ → ℕ) : Prop :=
  ∀ (N d : ℕ) (ι : Type) [Fintype ι], d ≤ N → Fintype.card ι ≤ N →
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d → ∀ t : ι → L, t ≠ 0 → ∀ H : ℝ,
      F N * (logHeight t + Real.log |(discr L : ℝ)| + 1) ≤ H →
      ∃ s : L, s ≠ 0 ∧ (∀ a, IsIntegral ℤ (s * t a)) ∧
        ∀ φ : L →+* ℂ, ∃ a, H - F N ≤ Real.log ‖φ (s * t a)‖ ∧
          ∀ a', Real.log ‖φ (s * t a')‖ ≤ H + F N

def LocalUnitScalingExistsWith (F : ℕ → ℕ) : Prop :=
  ∀ (N d : ℕ) (ι : Type) [Fintype ι], d ≤ N → Fintype.card ι ≤ N →
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d → ∀ t : ι → L, t ≠ 0 →
    ∀ S : Finset Nat.Primes,
      ∃ s : L, s ≠ 0 ∧ (∀ a, IsIntegral ℤ (s * t a)) ∧
        (∀ q ∈ S, ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
          ∃ a, w.valuation L (s * t a) = 1) ∧
        logHeight ![(1 : L), s] ≤ F N * (∑ a, logHeight ![(1 : L), t a] +
          Real.log |(discr L : ℝ)| + finrank ℚ L * (∑ q ∈ S, Real.log ((q : ℕ) : ℝ) + 1))

def PrimeIntegralBezoutWith (F : ℕ → ℕ) : Prop :=
  ∀ (N d g : ℕ) (ι : Type) [Fintype ι], d ≤ N → g ≤ N → Fintype.card ι ≤ N →
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    ∀ (ω : ι → L) (S : Finset Nat.Primes), ω ≠ 0 → (∀ f, IsIntegral ℤ (ω f)) →
      (∀ q ∈ S, ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
        ∃ f, w.valuation L (ω f) = 1) →
      ∃ A : ι → L, ∑ f, A f * ω f ^ g = 1 ∧
        (∀ f, ∀ q ∈ S, ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
          ((q : ℕ) : 𝓞 L) ∈ w.asIdeal → w.valuation L (A f) ≤ 1) ∧
        ∀ f, logHeight ![(1 : L), A f] ≤ F N * (∑ f', logHeight ![(1 : L), ω f'] +
          Real.log |(discr L : ℝ)| + finrank ℚ L * (∑ q ∈ S, Real.log ((q : ℕ) : ℝ) + 1))

def SmallIndexPrimitiveElementWith (c₀ F : ℕ → ℕ) : Prop :=
  ∀ N d : ℕ, d ≤ N → 0 < c₀ N ∧ ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    ∀ S : Finset Nat.Primes, ∃ θ : 𝓞 L, IntermediateField.adjoin ℚ {(θ : L)} = ⊤ ∧
      (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≠ 0 ∧
      (∀ q ∈ S, padicValNat (q : ℕ) (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤
        padicValNat (q : ℕ) (c₀ N)) ∧
      logHeight ![(1 : L), (θ : L)] ≤ F N * (Real.log |(discr L : ℝ)| +
        finrank ℚ L * (∑ q ∈ S, Real.log ((q : ℕ) : ℝ) + 1))

def SeparatedPrimitiveElementWith (F : ℕ → ℕ) : Prop :=
  ∀ N d : ℕ, d ≤ N → ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    ∀ H : ℝ, F N * (Real.log |(discr L : ℝ)| + 1) ≤ H →
      ∃ θ : 𝓞 L, IntermediateField.adjoin ℚ {(θ : L)} = ⊤ ∧
        (∀ φ : L →+* ℂ, Real.log ‖φ θ‖ ≤ H + F N) ∧
        (∀ φ ψ : L →+* ℂ, φ ≠ ψ → H - F N ≤ Real.log ‖φ θ - ψ θ‖) ∧
        logHeight ![(1 : L), (θ : L)] ≤ finrank ℚ L * (H + F N)

def ArchimedeanBezoutWith (F : ℕ → ℕ) : Prop :=
  ∀ (N d g : ℕ) (ι : Type) [Fintype ι], d ≤ N → g ≤ N → Fintype.card ι ≤ N →
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d → ∀ (ω : ι → L) (B : ℝ),
      (∀ φ : L →+* ℂ, ∃ f, Real.exp (-B) ≤ ‖φ (ω f)‖) →
      (∀ (φ : L →+* ℂ) f, ‖φ (ω f)‖ ≤ Real.exp B) →
      ∃ A : ι → L, ∑ f, A f * ω f ^ g = 1 ∧
        (∀ (φ : L →+* ℂ) f, ‖φ (A f)‖ ≤ Real.exp (F N * (B + 1))) ∧
        ∀ f, logHeight ![(1 : L), A f] ≤ F N * (∑ f', logHeight ![(1 : L), ω f'] +
          Real.log |(discr L : ℝ)| + finrank ℚ L * (B + 1))

def ConeCoordinateIntegralityWith (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N : ℕ), 𝒞.HasComplexityAtMost N → ∀ (L L' : Type) [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L'),
    (∀ G ∈ 𝒞.I, aeval (𝒞.combineConeCoordinates t y) G = 0) →
    (∀ s : L, (∀ a, IsIntegral ℤ (s * t a)) →
      ∀ j, IsIntegral ℤ (algebraMap L L' s ^ 𝒞.wt j * y j)) ∧
    ∀ (φ : L' →+* ℂ) j, ‖φ (y j)‖ ≤
      Real.exp (F N) * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j

def PowerBasisCoefficientBoundWith (F : ℕ → ℕ) : Prop :=
  ∀ (N d C₁ : ℕ), d ≤ N → C₁ ≤ N → ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    (∀ θ : L, IntermediateField.adjoin ℚ {θ} = ⊤ → (∀ φ : L →+* ℂ, ‖φ θ‖ ≤ Real.exp C₁) →
      (∀ φ ψ : L →+* ℂ, φ ≠ ψ → Real.exp (-(C₁ : ℝ)) ≤ ‖φ θ - ψ θ‖) →
      ∀ (α : L) (B : ℝ), (∀ φ : L →+* ℂ, ‖φ α‖ ≤ Real.exp B) →
        ∃ c : Fin (finrank ℚ L) → ℚ, α = ∑ k, (c k : L) * θ ^ (k : ℕ) ∧
          ∀ k, |(c k : ℝ)| ≤ Real.exp (B + F N)) ∧
    ∀ (θ : 𝓞 L), IntermediateField.adjoin ℚ {(θ : L)} = ⊤ → ∀ (q : Nat.Primes) (α : L),
      (∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
        w.valuation L α ≤ 1) →
      ∃ c : Fin (finrank ℚ L) → ℚ, α = ∑ k, (c k : L) * (θ : L) ^ (k : ℕ) ∧
        ∀ k, c k ≠ 0 → -(padicValNat (q : ℕ)
          (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index : ℤ) ≤ padicValRat (q : ℕ) (c k)

def MinpolyCoefficientHeightWith (F : ℕ → ℕ) : Prop :=
  ∀ N d : ℕ, d ≤ N → ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    ∀ θ : L, IntermediateField.adjoin ℚ {θ} = ⊤ →
      (∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤ F N * (logHeight ![(1 : L), θ] + 1)) ∧
      ∀ α : L, ∃ c : Fin (finrank ℚ L) → ℚ, α = ∑ k, (c k : L) * θ ^ (k : ℕ) ∧
        ∀ k, logHeight ![(1 : ℚ), c k] ≤
          F N * (logHeight ![(1 : L), θ] + logHeight ![(1 : L), α] + 1)

def ThetaConeRealizationWith (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g M N : ℕ), 𝒞.HasThetaFrameRealization g M → 𝒞.HasComplexityAtMost N →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → (∃ f, thetaFrameDeterminant M τ f ≠ 0) →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y →
      ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ)
        (thetaEquiv : 𝒞.θ ≃ ThetaCharacteristic g M) (frameEquiv : 𝒞.Φ ≃ Frame g M) (y' : 𝒞.η → L') (κ : ℂ),
        i'.comp (algebraMap L L') = i ∧ finrank L L' ≤ F N ∧ κ ≠ 0 ∧ y ≠ 0 ∧
        (∀ G ∈ 𝒞.I, aeval (𝒞.combineConeCoordinates (y ∘ thetaEquiv) y') G = 0) ∧
        (∃ α, aeval (𝒞.combineConeCoordinates (y ∘ thetaEquiv) y') (𝒞.Δ α) ≠ 0) ∧
        ∀ f, i' (aeval (𝒞.combineConeCoordinates (y ∘ thetaEquiv) y') (𝒞.W f)) = κ * thetaFrameDeterminant M τ (frameEquiv f)

def ComputableWeightHeightBound : Prop := ∃ F : ℕ → ℕ, Computable F ∧ WeightHeightBoundWith F

def ComputableDiscriminantBound : Prop := ∃ F : ℕ → ℕ, Computable F ∧ DiscriminantExtensionBoundWith F

def ComputableArchimedeanScaling : Prop := ∃ F : ℕ → ℕ, Computable F ∧ ArchimedeanScalingExistsWith F

def ComputableLocalUnitScaling : Prop := ∃ F : ℕ → ℕ, Computable F ∧ LocalUnitScalingExistsWith F

def ComputablePrimeBezout : Prop := ∃ F : ℕ → ℕ, Computable F ∧ PrimeIntegralBezoutWith F

def ComputableSeparatedPrimitive : Prop := ∃ F : ℕ → ℕ, Computable F ∧ SeparatedPrimitiveElementWith F

def ComputableArchimedeanBezout : Prop := ∃ F : ℕ → ℕ, Computable F ∧ ArchimedeanBezoutWith F

def ComputableConeIntegrality : Prop := ∃ F : ℕ → ℕ, Computable F ∧ ConeCoordinateIntegralityWith F

def ComputablePowerBasisBound : Prop := ∃ F : ℕ → ℕ, Computable F ∧ PowerBasisCoefficientBoundWith F

def ComputableMinpolyHeight : Prop := ∃ F : ℕ → ℕ, Computable F ∧ MinpolyCoefficientHeightWith F

def ComputableThetaConeRealization : Prop := ∃ F : ℕ → ℕ, Computable F ∧ ThetaConeRealizationWith F

def ComputableSmallIndexPrimitive : Prop :=
  ∃ c₀ F : ℕ → ℕ, Computable c₀ ∧ Computable F ∧ SmallIndexPrimitiveElementWith c₀ F

end ArithmeticCore.AbelianHeights2
