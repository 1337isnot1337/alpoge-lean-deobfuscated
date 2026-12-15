/- Reading edition
Defines theta chart rings and differential forms, then states reductions from logarithmic
lattice membership to upper bounds and finite support for finite-place logarithmic norms.
-/

module
public import P.AbelianHeights.T.TopFormHeightOverThetaFields
public import P.AbelianHeights.T.ThetaFunctionFieldEvaluations

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField Module IsDedekindDomain MvPolynomial

variable {g M : ℕ}

section importedCharts

variable {L F : Type} [Field L] [Field F] [Algebra L F]

def chartRing (hM : 0 < M) (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F)
    (b : ThetaCharacteristic g M) : Subalgebra L (thetaFunctionField hM ρ) :=
  Algebra.adjoin L ({k | IsAlgebraic L k} ∪
    Set.range fun c => thetaRatio2 hM ρ c / thetaRatio2 hM ρ b)

def integralChartRing [NumberField L] (hM : 0 < M)
    (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (b : ThetaCharacteristic g M) :
    Subring (thetaFunctionField hM ρ) :=
  Subring.closure ({k | ((algebraMap L (thetaFunctionField hM ρ)).comp
      (algebraMap (𝓞 L) L)).IsIntegralElem k} ∪
    Set.range fun c => thetaRatio2 hM ρ c / thetaRatio2 hM ρ b)

def chartDifferentialWedge (hM : 0 < M) (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F)
    (b : ThetaCharacteristic g M) (I : Fin g → ThetaCharacteristic g M) :
    ⋀[thetaFunctionField hM ρ]^g Ω[thetaFunctionField hM ρ⁄L] :=
  exteriorPower.ιMulti _ g fun j =>
    KaehlerDifferential.D L _ (thetaRatio2 hM ρ (I j) / thetaRatio2 hM ρ b)

end importedCharts

def inScaledLogSpan {L K : Type} [Field L] [Field K] [Algebra L K] (S : Subring K) (c : K)
    (ω : ⋀[K]^g Ω[K⁄L]) : Prop :=
  ∃ (n : ℕ) (a : Fin n → K) (u : Fin n → Fin g → Kˣ), (∀ j, a j ∈ S) ∧
    ω = c • ∑ j, a j • exteriorPower.ιMulti K g
      (fun i => ((u j i : K)⁻¹) • KaehlerDifferential.D L K (u j i))

namespace ImportedTopFormModel

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] (m : ImportedTopFormModel L K g)

def uniformLogLatticeMembership : Prop :=
  ∃ c : L, c ≠ 0 ∧ ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type) [Field K']
    [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K'] [IsScalarTower L K K']
    (w' : HeightOneSpectrum (𝓞 L')) (O : ValuationSubring K'),
    (∀ c' : L', w'.valuation L' c' ≤ 1 → algebraMap L' K' c' ∈ O) →
      InLogLattice2 O (algebraMap L K' c) (m.formIn2 L' K')

def finiteLogSpanCover : Prop :=
  ∃ (c : L) (n : ℕ) (S : Fin n → Subring K), c ≠ 0 ∧
    (∀ O : ValuationSubring K, (∀ a : 𝓞 L, algebraMap L K a ∈ O) → ∃ k, S k ≤ O.toSubring) ∧
    ∀ k, inScaledLogSpan (S k) (algebraMap L K c) (m.formIn2 L K)

end ImportedTopFormModel

def normalizedLogAbsBaseChange : Prop :=
  ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')), IsAbovePlace2 w w' →
    ∀ c : L, normalizedLogAbs2 w w' (algebraMap L L' c) = normalizedLogAbs2 w w c

def thetaFunctionNonvanishing : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), sourceSiegel τ →
    ∀ c : ThetaCharacteristic g M, ∃ z : Fin g → ℂ, thetaSeries M τ z c ≠ 0

def thetaCoordinateNonvanishing : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), sourceSiegel τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F), isThetaRealization L i τ M F ρ →
        ∀ c, thetaRatio2 hM ρ c ≠ 0

def thetaCoordinateNonvanishingReduction : Prop := thetaFunctionNonvanishing → thetaCoordinateNonvanishing

def valuationChartCover : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), sourceSiegel τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F), isThetaRealization L i τ M F ρ →
        ∀ O : ValuationSubring (thetaFunctionField hM ρ), ∃ b, ∀ c,
          thetaRatio2 hM ρ c / thetaRatio2 hM ρ b ∈ O

def valuationChartCoverReduction : Prop := thetaCoordinateNonvanishing → valuationChartCover

def regularFormChartExpansion : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ → ∀ m : ImportedTopFormModel L (thetaFunctionField hM ρ) g, m.Regular2 →
          ∀ b, ∃ (n : ℕ) (a : Fin n → thetaFunctionField hM ρ)
            (I : Fin n → Fin g → ThetaCharacteristic g M), (∀ j, a j ∈ chartRing hM ρ b) ∧
              m.formIn2 L (thetaFunctionField hM ρ) = ∑ j, a j • chartDifferentialWedge hM ρ b (I j)

def uniformChartLogSpan : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ → ∀ m : ImportedTopFormModel L (thetaFunctionField hM ρ) g, m.Regular2 →
          ∃ c : L, c ≠ 0 ∧ ∀ b, inScaledLogSpan (integralChartRing hM ρ b)
            (algebraMap L (thetaFunctionField hM ρ) c) (m.formIn2 L (thetaFunctionField hM ρ))

def chartLogSpanReduction : Prop := thetaCoordinateNonvanishing → regularFormChartExpansion → uniformChartLogSpan

def regularFormFiniteLogCover : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ → ∀ m : ImportedTopFormModel L (thetaFunctionField hM ρ) g, m.Regular2 →
          m.finiteLogSpanCover

def finiteLogCoverReduction : Prop := valuationChartCover → uniformChartLogSpan → regularFormFiniteLogCover

def logLatticeOfFiniteCover : Prop :=
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : ImportedTopFormModel L K g),
    m.finiteLogSpanCover → m.uniformLogLatticeMembership

def finLogNormBoundOfLogLattice : Prop :=
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : ImportedTopFormModel L K g),
    m.uniformLogLatticeMembership → ∃ c : L, c ≠ 0 ∧
      ∀ w : HeightOneSpectrum (𝓞 L), m.finLogNorm2 w ≤ (normalizedLogAbs2 w w c : EReal)

def finLogNormEventuallyNonnegative : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      thetaIdealDefinedOver L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ → ∀ m : ImportedTopFormModel L (thetaFunctionField hM ρ) g, m.Regular2 →
          ∀ᶠ w in Filter.cofinite, 0 ≤ m.finLogNorm2 w

def finiteSupportOfFinLogNormBounds : Prop :=
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : ImportedTopFormModel L K g),
    (∃ c : L, c ≠ 0 ∧ ∀ w, m.finLogNorm2 w ≤ (normalizedLogAbs2 w w c : EReal)) →
    (∀ᶠ w in Filter.cofinite, 0 ≤ m.finLogNorm2 w) → (Function.support m.finLogNorm2).Finite

def regularFormFinLogNormUpperBound : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ → ∀ m : ImportedTopFormModel L (thetaFunctionField hM ρ) g, m.Regular2 →
          ∃ c : L, c ≠ 0 ∧ ∀ w, m.finLogNorm2 w ≤ (normalizedLogAbs2 w w c : EReal)

def finLogNormUpperBoundAndFiniteSupport : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      thetaIdealDefinedOver L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ → ∀ m : ImportedTopFormModel L (thetaFunctionField hM ρ) g, m.Regular2 →
          (∃ c : L, c ≠ 0 ∧ ∀ w, m.finLogNorm2 w ≤ (normalizedLogAbs2 w w c : EReal)) ∧
          (Function.support m.finLogNorm2).Finite

end ArithmeticCore.AbelianHeights2
