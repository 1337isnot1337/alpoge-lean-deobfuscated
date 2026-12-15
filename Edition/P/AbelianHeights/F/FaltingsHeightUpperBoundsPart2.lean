/- Reading edition
Defines theta model data, explicit constants, discriminant bounds and torsion field
constructions. States how these combine into an upper bound on the relative height of
regular charts in terms of bad-place norms and discriminant.
-/

module
public import P.AbelianHeights.Z.ZilberPinkPipelineStatementsPart2
public import P.AbelianHeights.T.ThetaWronskianRelationStatements
public import P.AbelianHeights.L.LocalHeightBoundAssembly
public import P.AbelianHeights.R.RelativeHeightConductorAssembly
public import P.AbelianHeights.C.ComputableThetaHeightBounds
public import P.AbelianHeights.T.ThetaFunctionFieldDescent

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.FaltingsHeightBounds

open NumberField IsDedekindDomain Height Module

def HasQuarticRefNormalization (L : ℕ → ℕ) (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M →
    0 < N g M ∧ normalizedRefAfterQuarticExt g M hM (N g M)

def HasThetaModelData (L : ℕ → ℕ) (N δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M →
    0 < N g M ∧ 0 < b g M ∧ normalizedRefAfterQuarticExt g M hM (N g M) ∧
      thetaNullDetLowerBound g M (b g M) ∧ constantFunctionsRational g M hM ∧
      uniformDegreeBound g M hM (δ g M) ∧ thetaCoordsSeparatePoints g M hM

def thetaHeightConstant (N δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ) (g M d : ℕ) : ℝ :=
  d * (Real.log ((N g M * (δ g M).factorial ^ (4 * g) : ℕ) : ℝ) -
    Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M)))

def ThetaModelHeightBound (L : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M → ∀ d : ℕ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (K : Type) [Field K] [NumberField K] (i : K →+* ℂ) (y : ThetaCharacteristic g M → K),
      finrank ℚ K = d → isScaledEmbedding i (thetaConstant M τ) y →
      (∃ ζ : K, IsPrimitiveRoot ζ (M ^ 2)) → thetaIdealDefinedOver K i τ M →
      ∀ (F : Type) [Field F] [Algebra K F] (ρ : MvPolynomial (ThetaCharacteristic g M) K →ₐ[K] F),
        isThetaRealization K i τ M F ρ → ∀ m : ImportedTopFormModel K (thetaFunctionField hM ρ) g, m.Regular2 →
          m.relFaltingsHeight2 ≤ ((2 * logHeight y + C g M d : ℝ) : EReal)

def discriminantErrorTerm (D d : ℕ) : ℝ :=
  D * d * (Real.log D + Real.log D.factorial)

def DiscriminantBound (C : ℕ → ℕ → ℝ) : Prop :=
  ∀ D d : ℕ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L], finrank ℚ K = d → finrank K L ≤ D →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ w : HeightOneSpectrum (𝓞 K), w ∉ S → ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal →
        Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal) →
      Real.log |(discr L : ℝ)| ≤
        finrank K L * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) +
          C D d

def TorsionFieldConstruction (D : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → 8 ∣ M → ∀ g d : ℕ, 0 < D M g d ∧
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety2 K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (S : Finset (HeightOneSpectrum (𝓞 K))),
      finrank ℚ K = d → A.dim = g → sourceSiegel Ω → A.hasPeriodMatrix σ Ω →
      (∀ w ∉ S, A.HasGoodReductionAt2 w) →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
        (j : L →ₐ[K] AlgebraicClosure ℚ) (i : L →+* ℂ) (y : ThetaCharacteristic A.dim M → L),
        IsGalois K L ∧ finrank K L ≤ D M g d ∧ i.comp (algebraMap K L) = σ ∧
        isScaledEmbedding i (thetaConstant M Ω) y ∧ (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) ∧
        A.torsionDefinedOver (4 * M ^ 2) j ∧ ∀ w : HeightOneSpectrum (𝓞 K), w ∉ S →
          (((D M g d).factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal

def torsionFieldDegreeBound2 (M g d : ℕ) : ℕ :=
  ((4 * M ^ 2) ^ (2 * g)).factorial * (d * (4 * M ^ 2)) + 4 * M ^ 2

def HeightUpperBound2 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (g n d : ℕ) (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety2 K),
    finrank ℚ K = d → A.dim = g → A.hasSiegelPeriodMatrix →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.HasGoodReductionAt2 w) →
    ∀ m : ImportedTopFormModel K A.functionField2 g, m.Regular2 →
      m.relFaltingsHeight2 ≤ (((g + 1 / (n + 1 : ℝ)) *
        (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) + C g n d : ℝ) :
          EReal)

def heightBoundConstant (M₀ : ℕ → ℕ → ℕ) (errorTerm6 : ℕ → ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ)
    (complementDigitSum : ℕ → ℕ → ℝ) (g n d : ℕ) : ℕ :=
  ⌈(g + 1 / (n + 1 : ℝ)) * |complementDigitSum (D (8 * M₀ g n) g d) d| +
    ∑ d' ∈ Finset.range (D (8 * M₀ g n) g d * d + 1), (errorTerm6 g n (8 * M₀ g n) d' : ℝ)⌉₊

def ThetaHeightBoundFromData : Prop :=
  ∀ (L R : ℕ → ℕ) (N δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ), HasThetaModelData L N δ b →
    (∀ g, 0 < R g) → (∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → AlgebraicElementsAreRational g M hM) →
      ThetaModelHeightBound (fun g => L g * R g) (thetaHeightConstant N δ b)

def DiscriminantBoundInstance : Prop := DiscriminantBound discriminantErrorTerm

def TorsionFieldInstance : Prop := TorsionFieldConstruction torsionFieldDegreeBound2

def HeightBoundAssembly4 : Prop :=
  ∀ (M₀ : ℕ → ℕ → ℕ) (errorTerm6 : ℕ → ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ) (complementDigitSum : ℕ → ℕ → ℝ),
    faltingsHeightBoundWith M₀ errorTerm6 → TorsionFieldConstruction D → thetaModelOfPeriodMatrix →
      relHeightBaseChange → DiscriminantBound complementDigitSum → integralElementsConstant →
        ThetaIdealDefinedOverField → HeightUpperBound2 (heightBoundConstant M₀ errorTerm6 D complementDigitSum)

end ArithmeticCore.AbelianHeights2.FaltingsHeightBounds
