/- Reading edition
States product formulas, scaling rules for archimedean and finite local norms, a relative
height formula, theta ideal primality and homogeneity, existence of regular models, and
reductions between these.
-/

module
public import P.AbelianHeights.T.TopFormModelsAndLocalNormInfima

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField IsDedekindDomain MvPolynomial MeasureTheory

def archProductFormula : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (c : L), c ≠ 0 →
    ∑ s : L →+* ℂ, Real.log ‖s c‖ = Real.log |(Algebra.norm ℚ c : ℝ)|

def finiteProductFormula : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (c : L), c ≠ 0 →
    (Function.support fun w : HeightOneSpectrum (𝓞 L) =>
        (placeOrder2 w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)).Finite ∧
      ∑ᶠ w : HeightOneSpectrum (𝓞 L), (placeOrder2 w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal) =
        Real.log |(Algebra.norm ℚ c : ℝ)|

def archSqNormSmul : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m : ImportedTopFormModel L K g) (c : L)
    (hc : c ≠ 0) (s : L →+* ℂ), (m.smul c hc).archSqNorm2 s = (‖s c‖₊ : ENNReal) ^ 2 * m.archSqNorm2 s

def formInSmul : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : ImportedTopFormModel L K g)
    (c : L) (hc : c ≠ 0) (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [Algebra K K']
    [Algebra L K'] [IsScalarTower L K K'],
    (m.smul c hc).formIn2 L' K' = algebraMap L K' c • m.formIn2 L' K'

def formInEqOfTripleEq : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m m' : ImportedTopFormModel L K g), m.representsSameForm m' →
    ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L L'] [Algebra L' K'] [Algebra K K'] [Algebra L K']
      [IsScalarTower L L' K'] [IsScalarTower L K K'], m.formIn2 L' K' = m'.formIn2 L' K'

def finLogNormSmul : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : ImportedTopFormModel L K g)
    (c : L) (hc : c ≠ 0) (w : HeightOneSpectrum (𝓞 L)),
    (m.smul c hc).finLogNorm2 w =
      m.finLogNorm2 w + ((-((placeOrder2 w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)) : ℝ) : EReal)

def relHeightFormula : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : ImportedTopFormModel L K g),
    m.Regular2 → (Function.support m.finLogNorm2).Finite → (∀ w, m.finLogNorm2 w ≠ ⊤ ∧ m.finLogNorm2 w ≠ ⊥) →
    m.relFaltingsHeight2 = ((-((∑ᶠ w : HeightOneSpectrum (𝓞 L), (m.finLogNorm2 w).toReal) +
      ∑ s : L →+* ℂ, (1 / 2 : ℝ) * Real.log (m.archSqNorm2 s).toReal) : ℝ) : EReal)

def polyZeroSetNull : Prop :=
  ∀ (g : ℕ) (P : MvPolynomial (Fin g) ℂ), P ≠ 0 → volume {z : Fin g → ℂ | eval z P = 0} = 0

def archSqNormOfLe : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m m' : ImportedTopFormModel L K g),
    m.ring ≤ m'.ring → (∀ j, (m.coord j : K) = m'.coord j) → (m.coeff : K) = m'.coeff →
    ∀ s : L →+* ℂ, m.archSqNorm2 s = m'.archSqNorm2 s

def archSqNormOfTripleEq : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m m' : ImportedTopFormModel L K g),
    m.ring = m'.ring → m.representsSameForm m' → ∀ s : L →+* ℂ, m.archSqNorm2 s = m'.archSqNorm2 s

def commonRingEnlargement : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m m' : ImportedTopFormModel L K g),
    ∃ n n' : ImportedTopFormModel L K g, m.ring ≤ n.ring ∧ (∀ j, (m.coord j : K) = n.coord j) ∧
      (m.coeff : K) = n.coeff ∧ m'.ring ≤ n'.ring ∧ (∀ j, (m'.coord j : K) = n'.coord j) ∧
      (m'.coeff : K) = n'.coeff ∧ n.ring = n'.ring

def thetaDifferentiableLine : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), sourceSiegel τ → ∀ (c : ThetaCharacteristic g M) (z w : Fin g → ℂ),
    Differentiable ℂ fun t : ℂ => thetaSeries M τ (z + t • w) c

def thetaIdealPrime : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ), sourceSiegel τ →
    (thetaRelationIdeal L i τ M).IsPrime

def thetaIdealHomogeneous : Prop :=
  ∀ (g M : ℕ), 0 < g → ∀ (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ), sourceSiegel τ →
    ∀ P ∈ thetaRelationIdeal L i τ M, ∀ d : ℕ, homogeneousComponent d P ∈ thetaRelationIdeal L i τ M

def baseCoordNotInIdeal : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ), sourceSiegel τ →
    X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : ThetaCharacteristic g M) ∉ thetaRelationIdeal L i τ M

def existsTranscBasis : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ → ∃ x : Fin g → thetaFunctionField hM ρ, IsTranscendenceBasis L x

def existsRegularModel : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ → ∃ m : ImportedTopFormModel L (thetaFunctionField hM ρ) g, m.Regular2

def thetaIdealPrimeOfDiff : Prop := thetaDifferentiableLine → thetaIdealPrime

def archSqNormOfLeOfNull : Prop := polyZeroSetNull → archSqNormOfLe

def archSqNormTripleOfNull : Prop := polyZeroSetNull → archSqNormOfTripleEq

def finLogNormSmulOfFormIn : Prop := formInSmul → finLogNormSmul

def transcBasisOfIdeal : Prop :=
  thetaIdealHomogeneous → thetaIdealPrime → existsTranscBasis

def regularModelOfBasis : Prop := existsTranscBasis → existsRegularModel

def logLatticeNormalForm : Prop :=
  ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] (g : ℕ) (x : Fin g → K'),
    IsTranscendenceBasis L' x → (⊤ : IntermediateField L' K').FG →
    ∀ (w' : HeightOneSpectrum (𝓞 L')) (t : L'), t ≠ 0 →
    w'.valuation L' t < 1 →
    ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
      (∀ a : K', ∃ k : ℕ, algebraMap L' K' (t ^ k) * a ∈ O) ∧
      ∃ b : K', b ≠ 0 ∧ ∀ (c : K') (ω : ⋀[K']^g Ω[K'⁄L']), InLogLattice2 O c ω →
        ∃ a ∈ O, ω = (c * b * a) • exteriorPower.ιMulti K' g fun j => KaehlerDifferential.D L' K' (x j)

def logNormSetNonempty : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : ImportedTopFormModel L K g)
    (w : HeightOneSpectrum (𝓞 L)) (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type)
    [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K'] [IsScalarTower L K K']
    (w' : HeightOneSpectrum (𝓞 L')),
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
      (IsScalarTower.toAlgHom L L' K')) →
    IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤ → IsAbovePlace2 w w' →
    (m.localLogNormInfima (K' := K') w w').Nonempty

def logNormNonemptyOfNormal : Prop := logLatticeNormalForm → logNormSetNonempty

end ArithmeticCore.AbelianHeights2
